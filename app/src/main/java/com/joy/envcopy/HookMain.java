package com.joy.envcopy;

import android.app.Application;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.content.SharedPreferences;
import android.content.pm.PackageInfo;
import android.graphics.PixelFormat;
import android.graphics.Typeface;
import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.provider.Settings;
import android.util.AttributeSet;
import android.util.Base64;
import android.util.DisplayMetrics;
import android.view.Gravity;
import android.view.MotionEvent;
import android.view.View;
import android.view.ViewGroup;
import android.view.WindowManager;
import android.webkit.CookieManager;
import android.webkit.JavascriptInterface;
import android.webkit.WebView;
import android.widget.Button;
import android.widget.LinearLayout;
import android.widget.ScrollView;
import android.widget.TextView;
import android.widget.Toast;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.lang.ref.WeakReference;
import java.lang.reflect.Method;
import java.net.URLDecoder;
import java.security.SecureRandom;
import java.text.SimpleDateFormat;
import java.util.ArrayDeque;
import java.util.Collections;
import java.util.Date;
import java.util.Locale;
import java.util.Map;
import java.util.Properties;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import de.robv.android.xposed.IXposedHookLoadPackage;
import de.robv.android.xposed.XC_MethodHook;
import de.robv.android.xposed.XposedBridge;
import de.robv.android.xposed.XposedHelpers;
import de.robv.android.xposed.callbacks.XC_LoadPackage;

/**
 * 京东 JD_COOKIE 全字段自动采集模块（配合 JDOOOK 脚本使用）。
 *
 * 输出格式（与 JDOOOK 的 JD_COOKIE 写法一致）：
 *   pt_key=...;pt_pin=...;User-Agent=jdapp;...;uuid=...;x-api-eid-token=...;
 *   wg-sdk-token=...;d_brand=...;d_model=...;osVersion=...;build=...;clientVersion=...
 * 可选追加：area=...;longitude=...;latitude=...;unionId=...
 *
 * 采集来源（四路，互为兜底）：
 *   1. okhttp3 请求头（Cookie / User-Agent / x-api-eid-token / wg-sdk-token）
 *   2. okhttp3 表单体（uuid / d_brand / d_model / osVersion / build / clientVersion / area / lng / lat）
 *   3. URL 查询参数 + URLConnection 请求头
 *   4. SharedPreferences 本地存储
 *
 * 设计原则：
 *   - 仅作用于 com.jingdong.app.mall
 *   - 不包含任何网络代码，不存在上传路径
 *   - 必填字段集齐后自动拼接、写入剪贴板并弹「JD_COOKIE已复制」
 *   - 可选字段（wg-sdk-token / area / 经纬度 / unionId）晚到时会重新拼接再复制一次
 */
public class HookMain implements IXposedHookLoadPackage {

    private static final String TAG = "JoyEnvCopy";
    private static final String TARGET_PACKAGE = "com.jingdong.app.mall";

    // ---------------------------------------------------------------- 字段表

    /** 内部统一字段名（小写）→ JDOOOK 侧名称的映射见 assemble() */
    private static final String F_PT_KEY = "pt_key";
    private static final String F_PT_PIN = "pt_pin";
    private static final String F_UA = "user_agent";
    private static final String F_UUID = "uuid";
    private static final String F_EID = "eid_token";
    private static final String F_WG = "wg_token";
    private static final String F_BRAND = "d_brand";
    private static final String F_MODEL = "d_model";
    private static final String F_OS = "os_version";
    private static final String F_BUILD = "build";
    private static final String F_CLIENT = "client_version";
    private static final String F_AREA = "area";
    private static final String F_LNG = "longitude";
    private static final String F_LAT = "latitude";
    private static final String F_UNION = "unionid";

    /** JDOOOK 要求的必填项：缺任何一项都不复制，等下一批请求补齐 */
    private static final String[] REQUIRED = {
            F_PT_KEY, F_PT_PIN, F_UA, F_UUID, F_EID,
            F_BRAND, F_MODEL, F_OS, F_BUILD, F_CLIENT
    };

    /** 收集到的字段。hook 可能来自多个线程，用并发容器 */
    private static final Map<String, String> sFields = new ConcurrentHashMap<>();

    /** 上一次拼接复制出去的完整串，避免重复刷剪贴板 */
    private static volatile String sLastFull = null;

    private static Context sAppContext = null;

    // ---------------------------------------------------------------- 悬浮窗状态

    /** 是否主进程（悬浮窗只在主进程建，避免 :push 等子进程重复弹） */
    private static volatile boolean sIsMain = false;
    private static WindowManager sWm = null;
    private static TextView sOverlayView = null;
    /** 无悬浮窗权限时降级为 Toast 提示 */
    private static volatile boolean sOverlayFailed = false;
    /** 初始化只跑一次：防止京东启动流程里 onCreate 触发多次导致重复建窗 */
    private static volatile boolean sInitDone = false;
    /** 最近创建的 WebView（系统 / X5），用于直读 WebSettings 里的自定义 UA */
    private static WeakReference<WebView> sLastWebView = null;
    private static WeakReference<Object> sLastX5WebView = null;

    // ---------------------------------------------------------------- 内建日志

    /** 日志环形缓冲（悬浮窗点开可看、可复制，不用连 adb） */
    private static final ArrayDeque<String> sLogBuf = new ArrayDeque<>();
    private static final Object sLogLock = new Object();
    /** 当前进程短名（main / :web 之类），写进日志便于区分跨进程行为 */
    private static String sProcTag = "main";
    /** 日志面板窗口（防重复打开） */
    private static View sLogPanelView = null;

    /** UA 里兜底提取 build / clientVersion 用 */
    private static final Pattern P_APP_BUILD = Pattern.compile("appBuild/(\\d{5,8})");
    private static final Pattern P_UA_VERSION = Pattern.compile("^jdapp;[^;]+;([^;]+);");
    /** JSON body 里的 unionId（快递小哥用，抓包正文形态） */
    private static final Pattern P_UNION_ID = Pattern.compile("\"unionId\"\\s*:\\s*\"([0-9a-zA-Z_\\-]{16,64})\"");
    /**
     * wg-sdk-token / x-api-eid-token 兜底匹配：
     * 不管出现在头、表单值、URL 还是本地存储，只要文本里出现
     * jdd 开头、100~400 位的凭证串就按前缀分类（jdd01 → wg，其余 → eid）。
     */
    private static final Pattern P_JDD_TOKEN = Pattern.compile("jdd[0-9A-Za-z_\\-]{99,399}");
    /**
     * JSON 形态的字段扫描（"d_brand":"Xiaomi" / "uuid":"..." / "wg-sdk-token":"jdd01..."），
     * 主要吃 JS 桥回传与本地存储里的 JSON。
     */
    private static final Pattern P_JSON_KV = Pattern.compile(
            "(pt_key|pt_pin|uuid|d_brand|d_model|osVersion|os_version|build|clientVersion|client_version"
                    + "|wg-sdk-token|wgSdkToken|sdkToken|x-api-eid-token|area|lng|lat|unionId)"
                    + "[\"']?\\s*[:=]\\s*[\"']?([^\"'&;\\s},]+)",
            Pattern.CASE_INSENSITIVE);
    /** tttparams=带干扰前缀的 base64 JSON，里面带定位（un_area / gLng / gLat） */
    private static final Pattern P_TTTPARAMS = Pattern.compile("tttparams=([^&\\s\"'\\]]+)");
    /** JS 桥回传的 URL 编码 UA：ua=encodeURIComponent(navigator.userAgent) */
    private static final Pattern P_ENC_UA = Pattern.compile("ua=([^&\\s\"']+)");
    /**
     * 磁盘扫描用的完整 UA 匹配：jdapp; 开头、80~2000 个可打印字符
     * （完整 UA 含 ep 指纹段 + AppleWebKit/DongWebView 尾部约 630 字符，上限不能低）
     */
    private static final Pattern P_SP_UA =
            Pattern.compile("jdapp;[^\\x00-\\x08\\x0a-\\x1f\"<>]{80,2000}");

    @Override
    public void handleLoadPackage(XC_LoadPackage.LoadPackageParam lpparam) {
        if (!TARGET_PACKAGE.equals(lpparam.packageName)) {
            return;
        }
        log("进入京东进程: " + lpparam.processName);
        sIsMain = lpparam.processName == null
                || TARGET_PACKAGE.equals(lpparam.processName);
        // 进程短名，写日志用（main / :web / :push...）
        String pn = lpparam.processName;
        sProcTag = sIsMain ? "main"
                : (pn.length() > TARGET_PACKAGE.length()
                ? pn.substring(TARGET_PACKAGE.length()) : pn);

        // 0) 拿到 Application，用于弹 Toast / 写剪贴板
        hookApplication(lpparam);

        // 1) okhttp 请求头 + 表单体 + URL 参数（命中率最高）
        hookOkHttp(lpparam);

        // 2) URLConnection 请求头兜底
        hookHttpURLConnection(lpparam);

        // 3) SharedPreferences 兜底（pt_key / pt_pin 常落在这里）
        hookSharedPreferences(lpparam);

        // 4) WebView（H5）层：注入 JS + JS 桥。
        //    参考自 iOS 的 JDCK.dylib：wg-sdk-token 等字段走 H5 的 XHR/fetch，
        //    不经过 okhttp，必须进到 WebView 的 JS 环境里才能拿到。
        hookWebView();
        // 京东自研 DongWebView 可能基于腾讯 X5 内核，单独补一套（类不存在则静默跳过）
        hookX5WebView(lpparam);
    }

    // ---------------------------------------------------------------- 上下文

    private void hookApplication(XC_LoadPackage.LoadPackageParam lpparam) {
        try {
            XposedHelpers.findAndHookMethod(
                    Application.class, "onCreate", new XC_MethodHook() {
                        @Override
                        protected void afterHookedMethod(MethodHookParam param) {
                            sAppContext = (Context) param.thisObject;
                            // 主进程创建悬浮窗，实时展示采集进度（只初始化一次）
                            if (sIsMain && sAppContext != null && !sInitDone) {
                                sInitDone = true;
                                initOverlay(sAppContext);
                                // 参考 JDCK.dylib：设备参数本地合成（uuid 随机生成并持久化）
                                initDeviceParams(sAppContext);
                                // pt_key 藏在 WebView 的 cookie 库里（App 登录后同步给 H5），
                                // 启动后定时拉取，拿到 pt_key 为止
                                scheduleCookiePulls();
                            }
                        }
                    });
        } catch (Throwable t) {
            log("hook Application 失败: " + t);
        }
    }

    // ---------------------------------------------------------------- 悬浮窗

    /**
     * 创建进度悬浮窗（用京东自身的「显示在其他应用上层」权限）。
     * 无权限或创建失败时降级为 Toast，逐字段提示缺项。
     */
    private static void initOverlay(final Context ctx) {
        new Handler(Looper.getMainLooper()).post(new Runnable() {
            @Override
            public void run() {
                try {
                    if (!Settings.canDrawOverlays(ctx)) {
                        sOverlayFailed = true;
                        log("京东无悬浮窗权限，降级用 Toast 提示缺项");
                        return;
                    }
                    WindowManager wm = (WindowManager)
                            ctx.getSystemService(Context.WINDOW_SERVICE);
                    if (wm == null) {
                        sOverlayFailed = true;
                        return;
                    }
                    TextView tv = new TextView(ctx);
                    tv.setTextSize(11);
                    tv.setTextColor(0xFFFFFFFF);
                    tv.setBackgroundColor(0x99000000);
                    tv.setPadding(28, 14, 28, 14);

                    final WindowManager.LayoutParams lp = new WindowManager.LayoutParams();
                    lp.width = WindowManager.LayoutParams.WRAP_CONTENT;
                    lp.height = WindowManager.LayoutParams.WRAP_CONTENT;
                    lp.type = Build.VERSION.SDK_INT >= Build.VERSION_CODES.O
                            ? WindowManager.LayoutParams.TYPE_APPLICATION_OVERLAY
                            : WindowManager.LayoutParams.TYPE_PHONE;
                    // 不抢焦点但允许触摸：拖动换位置，不影响采集
                    lp.flags = WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE;
                    lp.format = PixelFormat.TRANSLUCENT;
                    lp.gravity = Gravity.TOP | Gravity.START;
                    lp.x = 40;
                    lp.y = 300;
                    // 关闭窗口动画：部分 ROM 上高频拖动会留残影/出现多个幻影窗口
                    lp.windowAnimations = 0;

                    // 参考 JDCK.dylib 的 onPan: 悬浮球，支持拖动；轻点（未拖动）打开日志面板
                    final WindowManager finalWm = wm;
                    tv.setOnTouchListener(new View.OnTouchListener() {
                        private float downRawX, downRawY;
                        private int startLpX, startLpY;
                        private long downTime;
                        private boolean moved;

                        @Override
                        public boolean onTouch(View v, MotionEvent ev) {
                            switch (ev.getActionMasked()) {
                                case MotionEvent.ACTION_DOWN:
                                    downRawX = ev.getRawX();
                                    downRawY = ev.getRawY();
                                    startLpX = lp.x;
                                    startLpY = lp.y;
                                    downTime = System.currentTimeMillis();
                                    moved = false;
                                    return true;
                                case MotionEvent.ACTION_MOVE:
                                    float dx = ev.getRawX() - downRawX;
                                    float dy = ev.getRawY() - downRawY;
                                    if (Math.abs(dx) > 12 || Math.abs(dy) > 12) {
                                        moved = true;
                                    }
                                    if (moved) {
                                        lp.x = startLpX + (int) dx;
                                        lp.y = startLpY + (int) dy;
                                        try {
                                            finalWm.updateViewLayout(v, lp);
                                        } catch (Throwable ignored) {
                                        }
                                    }
                                    return true;
                                case MotionEvent.ACTION_UP:
                                    // 未拖动 + 短按 = 点击 → 打开日志面板
                                    if (!moved && System.currentTimeMillis() - downTime < 600) {
                                        openLogPanel();
                                    }
                                    return true;
                                default:
                                    return false;
                            }
                        }
                    });

                    wm.addView(tv, lp);
                    sWm = wm;
                    sOverlayView = tv;
                    updateOverlay();
                    log("悬浮窗已创建");
                } catch (Throwable t) {
                    sOverlayFailed = true;
                    log("悬浮窗创建失败: " + t);
                }
            }
        });
    }

    /** 字段变化后刷新悬浮窗（或 Toast 兜底） */
    private static void updateOverlay() {
        final String text = buildStatusText();
        new Handler(Looper.getMainLooper()).post(new Runnable() {
            @Override
            public void run() {
                try {
                    if (sOverlayView != null) {
                        sOverlayView.setText(text);
                    } else if (sOverlayFailed && sAppContext != null && !text.startsWith("✅")) {
                        // 无悬浮窗权限：每有新字段时用 Toast 报一次当前缺项
                        Toast.makeText(sAppContext, "JoyEnvCopy " + text,
                                Toast.LENGTH_SHORT).show();
                    }
                } catch (Throwable t) {
                    log("悬浮窗刷新失败: " + t);
                }
            }
        });
    }

    /** 状态文案：如「7/10 缺: uuid,eid」，集齐后「✅ 10/10 已复制 JD_COOKIE」 */
    private static String buildStatusText() {
        int got = 0;
        for (String r : REQUIRED) {
            if (sFields.containsKey(r)) got++;
        }
        StringBuilder miss = new StringBuilder();
        for (String r : REQUIRED) {
            if (!sFields.containsKey(r)) {
                if (miss.length() > 0) miss.append(",");
                miss.append(displayName(r));
            }
        }
        if (miss.length() == 0) {
            return "✅ " + got + "/" + REQUIRED.length + " 已复制 JD_COOKIE";
        }
        return got + "/" + REQUIRED.length + " 缺: " + miss + "\n（点我看日志）";
    }

    /** 必填字段的短显示名 */
    private static String displayName(String field) {
        switch (field) {
            case F_PT_KEY: return "pt_key";
            case F_PT_PIN: return "pt_pin";
            case F_UA: return "UA";
            case F_UUID: return "uuid";
            case F_EID: return "eid";
            case F_BRAND: return "d_brand";
            case F_MODEL: return "d_model";
            case F_OS: return "osVersion";
            case F_BUILD: return "build";
            case F_CLIENT: return "clientVer";
            default: return field;
        }
    }

    /** 复制成功后 10 秒自动撤掉悬浮窗，不打扰正常使用 */
    private static void scheduleDismissOverlay() {
        new Handler(Looper.getMainLooper()).postDelayed(new Runnable() {
            @Override
            public void run() {
                try {
                    if (sOverlayView != null && sWm != null) {
                        sWm.removeView(sOverlayView);
                        sOverlayView = null;
                        log("悬浮窗已自动移除");
                    }
                } catch (Throwable ignored) {
                }
            }
        }, 10000);
    }

    // ---------------------------------------------------------------- 设备参数本地合成

    /**
     * 参考 JDCK.dylib（iOS）的做法：设备参数不依赖网络抓包，直接本地合成。
     *  - uuid：随机 32 位十六进制，存 SP 持久化复用（对应 iOS 的 jdck_uuid）
     *  - d_brand / d_model / osVersion：Build 信息
     *  - build / clientVersion：京东 App 自身的版本信息
     *  - UA：真实 UA 没抓到时按京东安卓 UA 模板拼一个
     * 只在缺项时填充（putDefault），之后真实抓到的值仍会覆盖。
     */
    private static void initDeviceParams(Context ctx) {
        try {
            // 1) uuid：持久化的随机 32 位十六进制
            String uuid = null;
            try {
                SharedPreferences sp = ctx.getSharedPreferences("joyenvcopy", Context.MODE_PRIVATE);
                uuid = sp.getString("uuid", null);
                if (uuid == null) {
                    uuid = randomHex(32);
                    sp.edit().putString("uuid", uuid).apply();
                }
            } catch (Throwable t) {
                log("读取持久化 uuid 失败: " + t);
            }
            if (uuid == null) {
                uuid = randomHex(32);
            }
            putDefault(F_UUID, uuid);

            // 2) 机型与系统版本
            putDefault(F_BRAND, Build.BRAND);
            putDefault(F_MODEL, Build.MODEL);
            putDefault(F_OS, Build.VERSION.RELEASE);

            // 3) 京东 App 版本信息 + UA 模板
            try {
                PackageInfo pi = ctx.getPackageManager().getPackageInfo(ctx.getPackageName(), 0);
                String build = String.valueOf(appVersionCode(pi));
                putDefault(F_BUILD, build);
                putDefault(F_CLIENT, pi.versionName);
                // UA 不合成：必须用带 ef/1;ep/%7B...%7D 指纹段的真实 UA
                //（JDOOOK 一致性校验需要），等 H5 的 navigator.userAgent 或请求头回传
            } catch (Throwable t) {
                log("读取京东包信息失败: " + t);
            }
            log("设备参数合成完成: uuid/d_brand/d_model/osVersion/build/clientVersion 已兜底");
        } catch (Throwable t) {
            log("设备参数合成失败: " + t);
        }
    }

    /** 只在缺项时填默认值，真实抓到的值随后仍会覆盖 */
    private static void putDefault(String field, String value) {
        if (value == null || value.isEmpty()) return;
        if (sFields.containsKey(field)) return;
        put(field, value);
    }

    /** 随机十六进制串（SecureRandom） */
    private static String randomHex(int chars) {
        try {
            byte[] buf = new byte[chars / 2];
            new SecureRandom().nextBytes(buf);
            StringBuilder sb = new StringBuilder();
            for (byte x : buf) {
                sb.append(Character.forDigit((x >> 4) & 0xF, 16));
                sb.append(Character.forDigit(x & 0xF, 16));
            }
            return sb.toString();
        } catch (Throwable t) {
            return null;
        }
    }

    /** 兼容新旧 API 的版本号读取 */
    private static long appVersionCode(PackageInfo pi) {
        try {
            if (Build.VERSION.SDK_INT >= 28) {
                return pi.getLongVersionCode();
            }
        } catch (Throwable ignored) {
        }
        return pi.versionCode;
    }

    // ---------------------------------------------------------------- 第一路：okhttp

    private void hookOkHttp(XC_LoadPackage.LoadPackageParam lpparam) {
        try {
            Class<?> builder = XposedHelpers.findClass(
                    "okhttp3.Request$Builder", lpparam.classLoader);
            log("找到 okhttp3.Request$Builder，开始安装 hook");
            XposedHelpers.findAndHookMethod(builder, "build", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    Object req = param.getResult();
                    if (req == null) return;
                    try {
                        // 1) 请求头
                        Object headers = XposedHelpers.callMethod(req, "headers");
                        int size = (Integer) XposedHelpers.callMethod(headers, "size");
                        for (int i = 0; i < size; i++) {
                            String hn = (String) XposedHelpers.callMethod(headers, "name", i);
                            String hv = (String) XposedHelpers.callMethod(headers, "value", i);
                            harvestHeader(hn, hv);
                        }

                        // 2) URL 查询参数（整串也扫一遍，防 token 藏在 path 里）
                        Object url = XposedHelpers.callMethod(req, "url");
                        if (url != null) {
                            parseQuery(url.toString());
                            scanJdd(url.toString());
                        }

                        // 3) 请求体：FormBody 逐项读，其它 body 走 toString 兜底
                        Object body = XposedHelpers.callMethod(req, "body");
                        if (body != null) {
                            harvestBody(body);
                        }
                    } catch (Throwable t) {
                        log("okhttp build 处理异常: " + t);
                    }
                }
            });
            log("okhttp hook 安装成功");
        } catch (Throwable t) {
            log("未找到 okhttp3.Request$Builder —— " + t);
        }
    }

    /**
     * 请求体采集。京东 api.m.jd.com 的 functionId 请求是标准 FormBody，
     * 里面正好带着 uuid / d_brand / d_model / osVersion / build / clientVersion 等字段。
     */
    private static void harvestBody(Object body) {
        try {
            Integer size = (Integer) XposedHelpers.callMethod(body, "size");
            for (int i = 0; i < size; i++) {
                String name = (String) XposedHelpers.callMethod(body, "name", i);
                String value = (String) XposedHelpers.callMethod(body, "value", i);
                putKnown(name, value);
                // body 字段本身是 JSON，里面可能藏 unionId / wg token / 设备字段 / tttparams
                scanUnionId(value);
                scanJdd(value);
                scanJsonKeys(value);
                scanKv(value);
            }
        } catch (Throwable ignore) {
            // 不是 FormBody：尝试 toString 再扫一遍（多数情况下拿不到有用内容，无害）
            try {
                Object s = XposedHelpers.callMethod(body, "toString");
                if (s instanceof String) {
                    scanKv((String) s);
                    scanUnionId((String) s);
                    scanJdd((String) s);
                }
            } catch (Throwable ignore2) {
                // 忽略
            }
        }
    }

    // ---------------------------------------------------------------- 第二路：URLConnection

    private void hookHttpURLConnection(XC_LoadPackage.LoadPackageParam lpparam) {
        try {
            XposedHelpers.findAndHookMethod(
                    "java.net.URLConnection", lpparam.classLoader,
                    "setRequestProperty", String.class, String.class, new XC_MethodHook() {
                        @Override
                        protected void beforeHookedMethod(MethodHookParam param) {
                            String name = (String) param.args[0];
                            String value = (String) param.args[1];
                            if (name == null || value == null) return;
                            harvestHeader(name, value);
                            // 有些实现直接把 k=v 串塞进头值，也扫一遍
                            scanKv(value);
                            scanJdd(value);
                        }
                    });
            log("URLConnection hook 安装成功");
        } catch (Throwable t) {
            log("hook setRequestProperty 失败: " + t);
        }
    }

    // ---------------------------------------------------------------- 第三路：SharedPreferences

    private void hookSharedPreferences(XC_LoadPackage.LoadPackageParam lpparam) {
        Class<?> spImpl;
        try {
            spImpl = XposedHelpers.findClass(
                    "android.app.SharedPreferencesImpl", lpparam.classLoader);
        } catch (Throwable t) {
            log("找不到 SharedPreferencesImpl: " + t);
            return;
        }

        try {
            XposedHelpers.findAndHookMethod(spImpl, "getString",
                    String.class, String.class, new XC_MethodHook() {
                        @Override
                        protected void afterHookedMethod(MethodHookParam param) {
                            String key = (String) param.args[0];
                            Object val = param.getResult();
                            if (val instanceof String) {
                                putKnown(key, (String) val);
                                scanKv((String) val);
                                scanJdd((String) val);
                                scanUnionId((String) val);
                                scanJsonKeys((String) val);
                            }
                        }
                    });
        } catch (Throwable t) {
            log("hook getString 失败: " + t);
        }

        try {
            XposedHelpers.findAndHookMethod(spImpl, "getAll", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    Object res = param.getResult();
                    if (res instanceof Map) {
                        for (Object o : ((Map<?, ?>) res).entrySet()) {
                            Map.Entry<?, ?> e = (Map.Entry<?, ?>) o;
                            if (e.getValue() instanceof String) {
                                putKnown(String.valueOf(e.getKey()), (String) e.getValue());
                                scanKv((String) e.getValue());
                                scanJdd((String) e.getValue());
                                scanUnionId((String) e.getValue());
                                scanJsonKeys((String) e.getValue());
                            }
                        }
                    }
                }
            });
        } catch (Throwable t) {
            log("hook getAll 失败: " + t);
        }

        // 4) 写入侧兜底（对应 iOS JDCK.dylib 的 setObject:forKey: hook）：
        //    京东写 SP 时同步采集，不依赖它之后再读
        try {
            Class<?> editor = XposedHelpers.findClass(
                    "android.app.SharedPreferencesImpl$EditorImpl", lpparam.classLoader);
            XposedHelpers.findAndHookMethod(editor, "putString",
                    String.class, String.class, new XC_MethodHook() {
                        @Override
                        protected void afterHookedMethod(MethodHookParam param) {
                            String key = (String) param.args[0];
                            String value = (String) param.args[1];
                            if (key == null || value == null) return;
                            putKnown(key, value);
                            scanKv(value);
                            scanJdd(value);
                            scanUnionId(value);
                            scanJsonKeys(value);
                        }
                    });
            log("EditorImpl putString hook 安装成功");
        } catch (Throwable t) {
            log("hook putString 失败: " + t);
        }
    }

    // ---------------------------------------------------------------- 第四路：WebView（H5）

    /**
     * WebView 层采集（参考 JDCK.dylib 的抓取路径）：
     *  1) WebView 构造时挂 JS 桥 jdckBridge
     *  2) loadUrl 后延迟注入补丁 JS，把 H5 里的 XHR/fetch/beacon 头、体、cookie 回传
     *  3) 主动从 CookieManager 拉 jd.com 域 cookie
     */
    private void hookWebView() {
        // 1) 各构造函数都挂上 JS 桥
        Class<?>[][] ctors = {
                {Context.class},
                {Context.class, AttributeSet.class},
                {Context.class, AttributeSet.class, int.class},
                {Context.class, AttributeSet.class, int.class, int.class},
        };
        for (Class<?>[] c : ctors) {
            try {
                XposedHelpers.findAndHookConstructor(WebView.class, c, new XC_MethodHook() {
                    @Override
                    protected void afterHookedMethod(MethodHookParam param) {
                        final WebView wv = (WebView) param.thisObject;
                        // 记下实例，供定时任务直读 WebSettings 里的自定义 UA
                        sLastWebView = new WeakReference<>(wv);
                        new Handler(Looper.getMainLooper()).post(new Runnable() {
                            @Override
                            public void run() {
                                try {
                                    wv.addJavascriptInterface(new JsBridge(), "jdckBridge");
                                    log("WebView 已挂 JS 桥");
                                } catch (Throwable t) {
                                    log("addJavascriptInterface 失败: " + t);
                                }
                            }
                        });
                    }
                });
            } catch (Throwable ignored) {
                // 某些构造函数在某些系统版本不存在，忽略
            }
        }
        log("WebView 构造 hook 安装完成");

        // 2) loadUrl 后延迟注入（页面加载前后各注一次，SPA 内跳转靠 __jdckPatched 去重）
        XC_MethodHook injectHook = new XC_MethodHook() {
            @Override
            protected void afterHookedMethod(MethodHookParam param) {
                scheduleInject((WebView) param.thisObject);
            }
        };
        try {
            XposedHelpers.findAndHookMethod(WebView.class, "loadUrl",
                    String.class, injectHook);
        } catch (Throwable t) {
            log("hook loadUrl(String) 失败: " + t);
        }
        try {
            XposedHelpers.findAndHookMethod(WebView.class, "loadUrl",
                    String.class, Map.class, injectHook);
        } catch (Throwable t) {
            log("hook loadUrl(String,Map) 失败: " + t);
        }

        // 3) 京东往 WebView 设置自定义 UA（含 ep 指纹段）的瞬间截获。
        //    注意：WebSettings 是框架抽象类，直接 hook 不会触发；
        //    真正生效的是下面第 4 条「getSettings 拿具体类再动态补 hook」。
        try {
            Class<?> ws = XposedHelpers.findClass("android.webkit.WebSettings", null);
            XposedHelpers.findAndHookMethod(ws, "setUserAgentString", String.class,
                    new XC_MethodHook() {
                        @Override
                        protected void beforeHookedMethod(MethodHookParam param) {
                            String ua = (String) param.args[0];
                            if (ua != null && ua.startsWith("jdapp;")) {
                                put(F_UA, ua);
                            }
                        }
                    });
            log("WebSettings.setUserAgentString hook 安装成功");
        } catch (Throwable t) {
            log("hook setUserAgentString 失败: " + t);
        }

        // 4) 关键路径：hook WebView.getSettings()，拿到运行时的具体实现类
        //    （WebView 提供方类，抽象基类的 hook 够不着），再对具体类补
        //    setUserAgentString / getUserAgentString —— 京东设自定义 UA 必命中
        try {
            XposedHelpers.findAndHookMethod(WebView.class, "getSettings", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    try {
                        Object settings = param.getResult();
                        if (settings == null) return;
                        hookSettingsClass(settings.getClass());
                        // 顺手读一次当前值
                        Object ua = XposedHelpers.callMethod(settings, "getUserAgentString");
                        if (ua instanceof String) {
                            put(F_UA, (String) ua);
                        }
                    } catch (Throwable t) {
                        log("getSettings 处理失败: " + t);
                    }
                }
            });
            log("WebView.getSettings hook 安装成功");
        } catch (Throwable t) {
            log("hook getSettings 失败: " + t);
        }
    }

    /** 已动态补 hook 的 WebSettings 具体类（防重复） */
    private static final Set<String> sHookedSettingsClasses =
            Collections.newSetFromMap(new ConcurrentHashMap<String, Boolean>());

    /**
     * 对 WebSettings 的具体实现类补 hook（set/getUserAgentString）。
     * 具体类可能是 chromium 的 AwSettings 适配类或 X5 的实现，
     * 拿到 Class 对象后 hook 不受类加载器限制。
     */
    private static void hookSettingsClass(Class<?> clazz) {
        String cn = clazz.getName();
        if (sHookedSettingsClasses.contains(cn)) return;
        sHookedSettingsClasses.add(cn);
        try {
            XposedHelpers.findAndHookMethod(clazz, "setUserAgentString", String.class,
                    new XC_MethodHook() {
                        @Override
                        protected void beforeHookedMethod(MethodHookParam p) {
                            String ua = (String) p.args[0];
                            log("捕获 setUserAgentString: " + brief(ua));
                            if (ua != null && ua.startsWith("jdapp;")) {
                                put(F_UA, ua);
                            }
                        }
                    });
            log("已动态 hook " + cn + ".setUserAgentString");
        } catch (Throwable t) {
            log("动态 hook " + cn + ".setUserAgentString 失败: " + t);
        }
        try {
            XposedHelpers.findAndHookMethod(clazz, "getUserAgentString", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam p) {
                    Object ua = p.getResult();
                    if (ua instanceof String && ((String) ua).startsWith("jdapp;")) {
                        put(F_UA, (String) ua);
                    }
                }
            });
        } catch (Throwable ignored) {
            // get 版本 hook 失败不影响 set 版本
        }
    }

    private static void scheduleInject(final WebView wv) {
        Runnable inject = new Runnable() {
            @Override
            public void run() {
                try {
                    wv.evaluateJavascript(INJECT_JS, null);
                } catch (Throwable t) {
                    log("注入 JS 失败: " + t);
                }
                pullWebCookies();
            }
        };
        try {
            wv.postDelayed(inject, 500);
            wv.postDelayed(inject, 2500);
        } catch (Throwable ignored) {
            // WebView 已销毁等情况，忽略
        }
    }

    /**
     * X5（com.tencent.smtt.sdk.WebView）支持：京东 DongWebView 可能基于 X5 内核。
     * 方法名与系统 WebView 一致，用反射调用；类不存在时静默跳过。
     */
    private void hookX5WebView(XC_LoadPackage.LoadPackageParam lpparam) {
        Class<?> x5;
        try {
            x5 = XposedHelpers.findClass("com.tencent.smtt.sdk.WebView", lpparam.classLoader);
        } catch (Throwable t) {
            log("未找到 X5 WebView，跳过");
            return;
        }
        log("找到 X5 WebView，开始安装 hook");

        // 1) 构造时挂 JS 桥
        Class<?>[][] ctors = {
                {Context.class},
                {Context.class, AttributeSet.class},
                {Context.class, AttributeSet.class, int.class},
                {Context.class, AttributeSet.class, int.class, int.class},
                {Context.class, AttributeSet.class, int.class, boolean.class},
        };
        for (Class<?>[] c : ctors) {
            try {
                XposedHelpers.findAndHookConstructor(x5, c, new XC_MethodHook() {
                    @Override
                    protected void afterHookedMethod(MethodHookParam param) {
                        final Object wv = param.thisObject;
                        // 记下实例，供定时任务直读 X5 WebSettings 里的自定义 UA
                        sLastX5WebView = new WeakReference<>(wv);
                        new Handler(Looper.getMainLooper()).post(new Runnable() {
                            @Override
                            public void run() {
                                try {
                                    XposedHelpers.callMethod(wv, "addJavascriptInterface",
                                            new JsBridge(), "jdckBridge");
                                    log("X5 WebView 已挂 JS 桥");
                                } catch (Throwable t) {
                                    log("X5 addJavascriptInterface 失败: " + t);
                                }
                            }
                        });
                    }
                });
            } catch (Throwable ignored) {
                // 某些构造函数不存在，忽略
            }
        }

        // 2) loadUrl 后延迟注入（反射版）
        XC_MethodHook injectHook = new XC_MethodHook() {
            @Override
            protected void afterHookedMethod(MethodHookParam param) {
                scheduleInjectX5(param.thisObject);
            }
        };
        try {
            XposedHelpers.findAndHookMethod(x5, "loadUrl", String.class, injectHook);
        } catch (Throwable t) {
            log("hook X5 loadUrl(String) 失败: " + t);
        }
        try {
            XposedHelpers.findAndHookMethod(x5, "loadUrl", String.class, Map.class, injectHook);
        } catch (Throwable t) {
            log("hook X5 loadUrl(String,Map) 失败: " + t);
        }

        // 3) X5 的 getSettings 同样动态补 hook（具体类 setUserAgentString/getUserAgentString）
        try {
            XposedHelpers.findAndHookMethod(x5, "getSettings", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    try {
                        Object settings = param.getResult();
                        if (settings == null) return;
                        hookSettingsClass(settings.getClass());
                        Object ua = XposedHelpers.callMethod(settings, "getUserAgentString");
                        if (ua instanceof String) {
                            put(F_UA, (String) ua);
                        }
                    } catch (Throwable ignored) {
                    }
                }
            });
            log("X5 getSettings hook 安装成功");
        } catch (Throwable ignored) {
            // X5 无此方法时静默
        }
    }

    /** X5 版延迟注入（反射调用，postDelayed / evaluateJavascript 签名与系统 WebView 相同） */
    private static void scheduleInjectX5(final Object wv) {
        Runnable inject = new Runnable() {
            @Override
            public void run() {
                try {
                    XposedHelpers.callMethod(wv, "evaluateJavascript", INJECT_JS, (Object) null);
                } catch (Throwable t) {
                    log("X5 注入 JS 失败: " + t);
                }
                pullWebCookies();
            }
        };
        try {
            XposedHelpers.callMethod(wv, "postDelayed", inject, Long.valueOf(500));
            XposedHelpers.callMethod(wv, "postDelayed", inject, Long.valueOf(2500));
        } catch (Throwable ignored) {
        }
    }

    /** 主动从 WebView 的 Cookie 管理器里拉京东域 cookie；同时直读 UA、合并跨进程字段 */
    private static void pullWebCookies() {
        // 0) 磁盘扫描：UA 还缺时，每 4 轮扫一次京东本地 SP/DB 文件（存盘的 UA 直接命中）
        sPullTick++;
        if (!sFields.containsKey(F_UA) && sPullTick % 4 == 1) {
            scanSpFiles();
        }
        // 1) UA：从最近的 WebView 的 WebSettings 直接读。
        //    京东会把带 ef/1;ep/%7B...%7D 指纹段的自定义 UA 设进 WebView，读出来就是完整原文
        try {
            WebView wv = sLastWebView == null ? null : sLastWebView.get();
            if (wv != null) {
                String ua = wv.getSettings().getUserAgentString();
                log("系统WebView UA=" + brief(ua));
                if (ua != null && !ua.startsWith("jdapp;")) {
                    log("UA 非 jdapp 开头，丢弃（京东可能尚未设置自定义 UA）");
                }
                if (ua != null) {
                    put(F_UA, ua);
                }
            } else {
                log("尚无 WebView 实例，无法直读 UA");
            }
        } catch (Throwable t) {
            log("拉取 WebView UA 失败: " + t);
        }
        // 2) X5 WebView 同理
        try {
            Object x5 = sLastX5WebView == null ? null : sLastX5WebView.get();
            if (x5 != null) {
                Object settings = XposedHelpers.callMethod(x5, "getSettings");
                if (settings != null) {
                    Object ua = XposedHelpers.callMethod(settings, "getUserAgentString");
                    log("X5 WebView UA=" + brief(ua));
                    if (ua instanceof String) {
                        put(F_UA, (String) ua);
                    }
                }
            }
        } catch (Throwable t) {
            log("拉取 X5 UA 失败: " + t);
        }
        // 3) 合并其它进程写入的共享字段（京东 WebView 常跑在子进程）
        loadSharedFields();
        // 4) cookie 库
        try {
            CookieManager cm = CookieManager.getInstance();
            if (cm == null) return;
            String[] urls = {"https://m.jd.com/", "https://h5.m.jd.com/",
                    "https://api.m.jd.com/", "https://wq.jd.com/"};
            for (String u : urls) {
                String ck = null;
                try {
                    ck = cm.getCookie(u);
                } catch (Throwable ignored) {
                }
                if (ck != null && !ck.isEmpty()) {
                    scanKv(ck);
                    scanJdd(ck);
                }
            }
        } catch (Throwable t) {
            log("拉取 WebView cookie 失败: " + t);
        }
    }

    /** 拉取轮次计数（磁盘扫描节流用） */
    private static int sPullTick = 0;

    /**
     * 直接扫京东本地存储文件找完整 UA（jdapp; 开头）。
     * UA 会出现在两类地方：WebView 的 WebSettings（需要实例）和原生请求头
     * （混淆 okhttp，hook 不上）；若京东把它存了盘，这里直接命中。
     * 扫 shared_prefs/*.xml 与 databases/*（单文件 ≤5MB）。
     */
    private static void scanSpFiles() {
        try {
            Context ctx = sAppContext;
            if (ctx == null) return;
            String dataDir = ctx.getApplicationInfo() != null
                    ? ctx.getApplicationInfo().dataDir : null;
            if (dataDir == null) return;
            File[] dirs = {new File(dataDir, "shared_prefs"), new File(dataDir, "databases")};
            int hits = 0;
            for (File dir : dirs) {
                File[] files = dir.listFiles();
                if (files == null) continue;
                for (File f : files) {
                    if (!f.isFile() || f.length() == 0 || f.length() > 5 * 1024 * 1024) continue;
                    try {
                        String s = new String(readFileBytes(f), "UTF-8");
                        Matcher m = P_SP_UA.matcher(s);
                        // 同一文件可能有多条 UA（含/不含 ep 指纹段），取最长的（最完整）
                        String best = null;
                        while (m.find()) {
                            String cand = unescapeJson(m.group());
                            if (best == null || cand.length() > best.length()) {
                                best = cand;
                            }
                        }
                        if (best != null) {
                            hits++;
                            log("磁盘命中 UA 候选 len=" + best.length() + " " + brief(best));
                            put(F_UA, best);
                        }
                    } catch (Throwable ignored) {
                        // 单个文件读不了就跳过
                    }
                }
            }
            log("磁盘扫描完成，命中 UA 的文件数=" + hits);
        } catch (Throwable t) {
            log("扫描本地文件失败: " + t);
        }
    }

    private static byte[] readFileBytes(File f) throws Exception {
        FileInputStream fis = null;
        try {
            java.io.ByteArrayOutputStream bos = new java.io.ByteArrayOutputStream();
            fis = new FileInputStream(f);
            byte[] buf = new byte[8192];
            int n;
            while ((n = fis.read(buf)) > 0) {
                bos.write(buf, 0, n);
            }
            return bos.toByteArray();
        } finally {
            if (fis != null) {
                try {
                    fis.close();
                } catch (Throwable ignored) {
                }
            }
        }
    }

    /**
     * 启动后定时拉：前 18 次每 10 秒，之后降频到每 30 秒，
     * 直到 pt_key 和 UA 都拿到才停。
     * pt_key 在登录后由京东同步进 WebView cookie 库；UA 由 WebSettings 直读。
     */
    private static void scheduleCookiePulls() {
        final Runnable[] holder = new Runnable[1];
        final int[] fast = {0};
        holder[0] = new Runnable() {
            @Override
            public void run() {
                pullWebCookies();
                if (sFields.containsKey(F_PT_KEY) && sFields.containsKey(F_UA)) {
                    log("定时拉取：已拿到 pt_key 和 UA，停止");
                    return;
                }
                long delay = (fast[0]++ < 18) ? 10000 : 30000;
                new Handler(Looper.getMainLooper()).postDelayed(holder[0], delay);
            }
        };
        // 3 秒后开始（给 WebView 初始化留时间）
        new Handler(Looper.getMainLooper()).postDelayed(holder[0], 3000);
    }

    // ---------------------------------------------------------------- 跨进程共享

    /**
     * WebView 可能跑在子进程，各进程采集结果不互通。
     * 参考 JDCK.dylib 的 state 文件做法：字段落到京东私有目录的文件，
     * 主进程定期合并（<filesDir>/joyenvcopy_fields.prop）。
     */
    private static File sharedFieldsFile(Context ctx) {
        return new File(ctx.getFilesDir(), "joyenvcopy_fields.prop");
    }

    private static void persistFields() {
        try {
            Context ctx = sAppContext;
            if (ctx == null) return;
            Properties p = new Properties();
            p.putAll(sFields);
            FileOutputStream fos = null;
            try {
                fos = new FileOutputStream(sharedFieldsFile(ctx));
                p.store(fos, "joyenvcopy");
            } finally {
                if (fos != null) {
                    try {
                        fos.close();
                    } catch (Throwable ignored) {
                    }
                }
            }
        } catch (Throwable t) {
            log("写字段文件失败: " + t);
        }
    }

    /** 主进程合并共享文件里其它进程写下的字段 */
    private static void loadSharedFields() {
        try {
            Context ctx = sAppContext;
            if (ctx == null) return;
            File f = sharedFieldsFile(ctx);
            if (!f.exists()) return;
            Properties p = new Properties();
            FileInputStream fis = null;
            try {
                fis = new FileInputStream(f);
                p.load(fis);
            } finally {
                if (fis != null) {
                    try {
                        fis.close();
                    } catch (Throwable ignored) {
                    }
                }
            }
            boolean added = false;
            for (String k : p.stringPropertyNames()) {
                String v = p.getProperty(k);
                if (v == null || v.isEmpty() || sFields.containsKey(k)) continue;
                sFields.put(k, v);
                log("从共享文件合并 " + k + " (len=" + v.length() + ")");
                added = true;
            }
            if (added) {
                tryAssemble();
                updateOverlay();
            }
        } catch (Throwable t) {
            log("读字段文件失败: " + t);
        }
    }

    /**
     * 注入到京东 H5 页面的 JS：补丁 XHR/fetch/sendBeacon，
     * 把头、体、URL、document.cookie 全部回传给原生桥（原生侧统一解析）。
     * 只用单引号，方便嵌入 Java 字符串。
     */
    private static final String INJECT_JS =
            "(function(){if(window.__jdckPatched)return;window.__jdckPatched=1;"
            + "function send(s){try{if(window.jdckBridge){window.jdckBridge.post(''+s);}}catch(e){}}"
            + "function bodyStr(b){try{if(!b)return '';if(typeof b==='string')return b;"
            + "if(typeof URLSearchParams!=='undefined'&&b instanceof URLSearchParams)return b.toString();"
            + "if(typeof FormData!=='undefined'&&b instanceof FormData){var a=[];"
            + "b.forEach(function(v,k){try{a.push(k+'='+((typeof v==='string')?v:('[blob '+k+']')));}catch(e){}});"
            + "return a.join('&');}return ''+b;}catch(e){return '';}}"
            + "var op=XMLHttpRequest.prototype.open,os=XMLHttpRequest.prototype.send,osh=XMLHttpRequest.prototype.setRequestHeader;"
            + "XMLHttpRequest.prototype.open=function(m,u){try{this.__jdckU=''+u;}catch(e){}return op.apply(this,arguments);};"
            + "XMLHttpRequest.prototype.setRequestHeader=function(k,v){try{send('hdr '+k+'='+v+' &url='+this.__jdckU);}catch(e){}return osh.apply(this,arguments);};"
            + "XMLHttpRequest.prototype.send=function(b){try{send('xhr body='+bodyStr(b)+' &url='+this.__jdckU+' &cookie='+(document.cookie||''));}catch(e){}return os.apply(this,arguments);};"
            + "if(window.fetch){var f=window.fetch;window.fetch=function(i,o){try{var u=(typeof i==='string')?i:((i&&i.url)||'');"
            + "var s='fetch body='+bodyStr(o&&o.body)+' &headers='+JSON.stringify(((o&&o.headers)||{}))+' &url='+u+' &cookie='+(document.cookie||'');"
            + "send(s);}catch(e){}return f.apply(this,arguments);};}"
            + "if(navigator.sendBeacon){var sb=navigator.sendBeacon.bind(navigator);"
            + "navigator.sendBeacon=function(u,b){try{send('beacon body='+bodyStr(b)+' &url='+u+' &cookie='+(document.cookie||''));}catch(e){}return sb(u,b);};}"
            + "try{send('init ua='+encodeURIComponent(navigator.userAgent)+' cookie='+(document.cookie||''));}catch(e){}"
            + "})();";

    /**
     * JS 桥：H5 页面里补丁后的 XHR/fetch 回传到这里，交给统一的文本扫描。
     */
    public static class JsBridge {
        @JavascriptInterface
        public void post(String data) {
            if (data == null || data.isEmpty()) return;
            scanKv(data);
            scanJsonKeys(data);
            scanJdd(data);
            scanUnionId(data);
        }
    }

    // ---------------------------------------------------------------- 采集入口

    /**
     * 头名 + 头值（也用于 URLConnection / 查询参数名值对）的统一入口。
     */
    private static void harvestHeader(String name, String value) {
        if (name == null || value == null) return;
        String ln = name.trim().toLowerCase();
        String v = value.trim();
        if (v.isEmpty()) return;

        if (ln.equals("cookie") || ln.equals("set-cookie")) {
            scanKv(v);
        } else if (ln.equals("user-agent") || ln.equals("ua")) {
            put(F_UA, v);
        } else if (ln.equals("x-api-eid-token") || ln.equals("eid-token")) {
            put(F_EID, v);
        } else if (ln.contains("wg") && (ln.contains("token") || ln.contains("sdk"))) {
            put(F_WG, v);
        } else {
            scanKv(v);
        }
        // wg-sdk-token 不一定带标准头名：值内容兜底扫一遍
        scanJdd(v);
    }

    /**
     * 解析 URL 查询串（?a=b&c=d 形式）里的已知字段。
     */
    private static void parseQuery(String url) {
        if (url == null) return;
        int q = url.indexOf('?');
        if (q < 0 || q == url.length() - 1) return;
        String query = url.substring(q + 1);
        // 去掉 fragment
        int h = query.indexOf('#');
        if (h >= 0) query = query.substring(0, h);
        String[] pairs = query.split("&");
        for (String p : pairs) {
            int e = p.indexOf('=');
            if (e <= 0) continue;
            putKnown(p.substring(0, e), p.substring(e + 1));
            // 参数值里也可能直接就是一段 jdd 凭证
            scanJdd(p.substring(e + 1));
        }
    }

    /**
     * 「参数名 → 字段」的精确匹配（FormBody / SP 键 / 查询参数共用）。
     */
    private static void putKnown(String name, String value) {
        if (name == null || value == null || value.isEmpty()) return;
        String ln = name.trim().toLowerCase();
        switch (ln) {
            case "pt_key": put(F_PT_KEY, value); break;
            case "pt_pin": case "pin": put(F_PT_PIN, value); break;
            case "uuid": case "uuidv2": put(F_UUID, value); break;
            case "x-api-eid-token": case "eid-token":
            case "3ab9d23f7a4b3css": case "jstoken": put(F_EID, value); break;
            case "wg-sdk-token": case "wgtoken": case "wg_token":
            case "wgsdktoken": case "sdktoken": put(F_WG, value); break;
            case "d_brand": put(F_BRAND, value); break;
            case "d_model": put(F_MODEL, value); break;
            case "osversion": case "os_version": put(F_OS, value); break;
            case "build": case "appbuild": put(F_BUILD, value); break;
            case "clientversion": case "client_version":
            case "version": put(F_CLIENT, value); break;
            case "area": put(F_AREA, value); break;
            case "lng": case "longitude": put(F_LNG, value); break;
            case "lat": case "latitude": put(F_LAT, value); break;
            case "unionid": put(F_UNION, value); break;
            case "user-agent": case "useragent": case "user_agent": case "ua":
                put(F_UA, value); break;
            default: break;
        }
    }

    /**
     * 在任意文本里找「token=值」形态的已知字段（Cookie 串、SP 值等）。
     */
    private static void scanKv(String src) {
        if (src == null || src.length() < 5) return;
        findToken(src, "pt_key", F_PT_KEY);
        findToken(src, "pt_pin", F_PT_PIN);
        findToken(src, "uuid", F_UUID);
        findToken(src, "x-api-eid-token", F_EID);
        findToken(src, "wg-sdk-token", F_WG);
        findToken(src, "sdktoken", F_WG);
        // 京东 eid cookie（真实抓包确认）：3AB9D23F7A4B3CSS=jdd03...
        findToken(src, "3ab9d23f7a4b3css", F_EID);
        findToken(src, "jstoken", F_EID);
        findToken(src, "d_brand", F_BRAND);
        findToken(src, "d_model", F_MODEL);
        findToken(src, "osversion", F_OS);
        findToken(src, "build", F_BUILD);
        findToken(src, "clientversion", F_CLIENT);
        findToken(src, "area", F_AREA);
        findToken(src, "lng", F_LNG);
        findToken(src, "lat", F_LAT);
        // UA（SP / 回传文本里可能带）
        findToken(src, "user-agent", F_UA);
        // JS 桥回传的 URL 编码 UA（ua=%E5...）
        scanEncUa(src);
        // tttparams（referer/正文里的带干扰 base64，含定位）
        scanTttparams(src);
    }

    /** JS 桥回传的 URL 编码 UA：解码后原样入库（含 ep 指纹段） */
    private static void scanEncUa(String src) {
        if (src == null || src.length() < 10) return;
        Matcher m = P_ENC_UA.matcher(src);
        while (m.find()) {
            String enc = m.group(1);
            try {
                String ua = URLDecoder.decode(enc, "UTF-8");
                if (ua.startsWith("jdapp;")) {
                    put(F_UA, ua);
                }
            } catch (Throwable ignored) {
            }
        }
    }

    /** 找 token=（忽略大小写），取到分隔符为止的值 */
    private static void findToken(String src, String token, String field) {
        String lower = src.toLowerCase();
        String needle = token + "=";
        int idx = lower.indexOf(needle);
        if (idx < 0) return;
        String after = src.substring(idx + needle.length());
        int end = after.length();
        for (int i = 0; i < after.length(); i++) {
            if (isSeparator(after.charAt(i))) {
                end = i;
                break;
            }
        }
        String v = after.substring(0, end).trim();
        if (!v.isEmpty()) {
            put(field, v);
        }
    }

    /** JSON body 里的 unionId（注意不是 shareUnionId） */
    private static void scanUnionId(String src) {
        if (src == null || src.length() < 20) return;
        Matcher m = P_UNION_ID.matcher(src);
        if (m.find()) {
            put(F_UNION, m.group(1));
        }
    }

    /**
     * jdd 凭证兜底扫描（wg-sdk-token / x-api-eid-token）。
     * 京东可能用非标准头名或把凭证藏在 body / URL / SP 里，
     * 因此只认值本身的形态：jdd 开头、100~400 位。
     * 分类规则与 JDOOOK 一致：jdd01 开头 → wg-sdk-token，其余 → x-api-eid-token。
     * 已有正规来源的值优先，这里只在缺项时补位，避免互相覆盖。
     */
    private static void scanJdd(String src) {
        if (src == null || src.length() < 103) return;
        Matcher m = P_JDD_TOKEN.matcher(src);
        while (m.find()) {
            String v = m.group();
            // 没有来源名时按前缀分：jdd01 = wg，其它 jdd = eid（JDOOOK README 规则）
            if (v.startsWith("jdd01")) {
                if (!sFields.containsKey(F_WG)) {
                    put(F_WG, v);
                }
            } else {
                if (!sFields.containsKey(F_EID)) {
                    put(F_EID, v);
                }
            }
        }
    }

    /**
     * JSON 形态的字段扫描（"d_brand":"Xiaomi" / "wg-sdk-token":"jdd01..."）。
     * 主要吃 JS 桥回传与本地存储里的 JSON，key 统一交给 putKnown 归一化。
     */
    private static void scanJsonKeys(String src) {
        if (src == null || src.length() < 6) return;
        Matcher m = P_JSON_KV.matcher(src);
        while (m.find()) {
            putKnown(m.group(1), m.group(2));
        }
    }

    /**
     * tttparams 解码（真实抓包确认：referer / 正文里带 6 位干扰前缀，
     * 尾部被干扰码弄坏，参考 JDOOOK 的做法截断尾部再解）。
     * 里面是定位 JSON：un_area / lbsArea / gLng / gLat / lbsLng / lbsLat。
     */
    private static void scanTttparams(String src) {
        if (src == null || src.length() < 30) return;
        Matcher m = P_TTTPARAMS.matcher(src);
        while (m.find()) {
            String enc = m.group(1);
            try {
                enc = URLDecoder.decode(enc, "UTF-8");
            } catch (Throwable ignored) {
            }
            String json = decodeB64Json(enc);
            if (json != null) {
                log("tttparams 解码成功 (len=" + json.length() + ")");
                scanJsonKeys(json);
            }
        }
    }

    /** 从干扰码包着的 base64 里解出 JSON：找 eyJ 开始，尾部逐位截断再试 */
    private static String decodeB64Json(String enc) {
        int idx = enc.indexOf("eyJ");
        if (idx < 0) return null;
        String body = enc.substring(idx).replaceAll("[^A-Za-z0-9+/\\-_]", "");
        for (int cut = 0; cut <= 6 && cut < body.length(); cut++) {
            String t = body.substring(0, body.length() - cut);
            int rem = t.length() % 4;
            if (rem == 1) t = t.substring(0, t.length() - 1);
            // 先按标准 base64 解，失败再按 URL_SAFE 解
            for (int mode = 0; mode < 2; mode++) {
                try {
                    byte[] d = Base64.decode(t, mode == 0
                            ? Base64.DEFAULT : Base64.URL_SAFE);
                    String s = new String(d, "UTF-8");
                    int a = s.indexOf('{');
                    int b = s.lastIndexOf('}');
                    if (a >= 0 && b > a) {
                        return s.substring(a, b + 1);
                    }
                } catch (Throwable ignored) {
                    // 这个截断点不对，继续试
                }
            }
        }
        return null;
    }

    // ---------------------------------------------------------------- 字段校验与入库

    /**
     * 入库统一入口：先按 JDOOOK 的要求校验形态，再决定是否保存。
     */
    private static void put(String field, String rawValue) {
        if (rawValue == null) return;
        String v = rawValue.trim();
        if (v.isEmpty()) return;
        // 兜底：任何来源的 UA 若带 JSON 转义的 "\/"（M\/5.0），先还原成 "/"
        if (F_UA.equals(field) && v.contains("\\/")) {
            v = v.replace("\\/", "/");
        }
        // 按 JDOOOK README：wg-sdk-token 是 jdd01 开头；x-api-eid-token 是 jdd 开头（不限 jdd03）。
        // 来源名明确时以来源为准，只纠正明显冲突的（jdd01 不能当 eid、非 jdd01 不能当 wg）
        if (v.startsWith("jdd")) {
            if (F_EID.equals(field) && v.startsWith("jdd01")) {
                field = F_WG;
            } else if (F_WG.equals(field) && !v.startsWith("jdd01")) {
                field = F_EID;
            }
        }
        if (!validate(field, v)) return;

        String old = sFields.get(field);
        if (v.equals(old)) return; // 已有同值，去重
        // UA 取更完整的（含 ep 指纹段的更长版本优先，不被短版覆盖）
        if (F_UA.equals(field) && old != null && v.length() <= old.length()) return;

        sFields.put(field, v);
        log("收集到 " + field + " (len=" + v.length() + ")");
        // 跨进程共享：落文件，供主进程合并
        persistFields();

        // UA 兜底：build / clientVersion 没单独拿到时，从 UA 里解析
        if (F_UA.equals(field)) {
            deriveFromUa(v);
        }

        tryAssemble();
        // 悬浮窗 / Toast 实时刷新进度
        updateOverlay();
    }

    /** 从 jdapp UA 里兜底提取 build 与 clientVersion */
    private static void deriveFromUa(String ua) {
        if (!sFields.containsKey(F_BUILD)) {
            Matcher m = P_APP_BUILD.matcher(ua);
            if (m.find()) {
                sFields.put(F_BUILD, m.group(1));
                log("从 UA 兜底取得 build=" + m.group(1));
            }
        }
        if (!sFields.containsKey(F_CLIENT)) {
            Matcher m = P_UA_VERSION.matcher(ua);
            if (m.find()) {
                sFields.put(F_CLIENT, m.group(1));
                log("从 UA 兜底取得 clientVersion=" + m.group(1));
            }
        }
    }

    /**
     * 按 JDOOOK README 的字段要求做形态校验，不合格的值直接丢弃。
     */
    private static boolean validate(String field, String v) {
        // UA 带 ef/1;ep/%7B...%7D 指纹段时约 590 字符，上限单独放到 2048；
        // 其它字段维持 512 的防御性上限
        int maxLen = F_UA.equals(field) ? 2048 : 512;
        if (v.length() > maxLen) return false;
        switch (field) {
            case F_PT_KEY:
                return v.length() >= 20 && v.indexOf(' ') < 0;
            case F_PT_PIN:
                return v.length() <= 64;
            case F_UA:
                return v.startsWith("jdapp;");
            case F_UUID:
                // 32~40 位十六进制
                return v.matches("[0-9a-fA-F]{32,40}");
            case F_EID:
                // JDOOOK README：jdd 开头，长度 100~400
                return v.startsWith("jdd") && v.length() >= 100 && v.length() <= 400;
            case F_WG:
                // wg-sdk-token 只认 jdd01 开头，长度至少 100
                return v.startsWith("jdd01") && v.length() >= 100;
            case F_BRAND:
            case F_MODEL:
                return isPlainTextDevice(v);
            case F_OS:
                return v.matches("[0-9][0-9.]{0,7}");
            case F_BUILD:
                // 5~8 位数字
                return v.matches("[0-9]{5,8}");
            case F_CLIENT:
                return v.matches("[0-9][0-9.]{0,11}");
            case F_AREA:
                // "0_0_0_0" 这类空定位不算
                return v.length() >= 6 && v.length() <= 64 && !v.matches("[0_]+");
            case F_LNG:
            case F_LAT:
                return v.matches("-?[0-9]{1,3}\\.[0-9]+");
            case F_UNION:
                return v.length() >= 16 && v.length() <= 64;
            default:
                return false;
        }
    }

    /** d_brand / d_model 只认明文机型，密文（长十六进制/疑似 base64）丢掉 */
    private static boolean isPlainTextDevice(String s) {
        if (s.length() < 2 || s.length() > 64) return false;
        if (s.matches("[0-9a-fA-F]{16,}")) return false; // 密文
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c <= 0x20 || c == '%' || c == '=' || c == '+') return false;
        }
        return true;
    }

    /** 分隔符：兼容半角全角 */
    private static boolean isSeparator(char c) {
        switch (c) {
            case ';': case ',': case '&': case '"': case '\'':
            case ' ': case '\t': case '\n': case '\r':
            case '\uFF1B': case '\uFF0C': case '\uFF1A': case '\uFF06': case '\u3000':
                return true;
            default:
                return false;
        }
    }

    // ---------------------------------------------------------------- 拼接与复制

    /** 必填集齐才拼；可选字段晚到时字符串会变化，变化才重新复制 */
    private static void tryAssemble() {
        for (String r : REQUIRED) {
            if (!sFields.containsKey(r)) {
                log("还缺: " + missingList());
                return;
            }
        }
        String full = assemble();
        if (full.equals(sLastFull)) return;
        sLastFull = full;
        log("【集齐】完整 JD_COOKIE: " + full);
        copyToClipboard(full);
        // 悬浮窗显示成功状态，10 秒后自动撤掉
        scheduleDismissOverlay();
    }

    private static String missingList() {
        StringBuilder sb = new StringBuilder();
        for (String r : REQUIRED) {
            if (!sFields.containsKey(r)) {
                if (sb.length() > 0) sb.append(",");
                sb.append(r);
            }
        }
        return sb.toString();
    }

    /**
     * 反转义 JSON 字符串转义。UA 现在多从京东存盘的 JSON 文件里抠出来，
     * 其中 "/" 会被写成 "\/"（如 M\/5.0、appBuild\/102649），原样复制出去会导致
     * JDOOOK 解析出带反斜杠的畸形 UA。只处理 JSON 标准转义，其它原样保留。
     */
    private static String unescapeJson(String s) {
        if (s == null || s.indexOf('\\') < 0) return s;
        StringBuilder sb = new StringBuilder(s.length());
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c != '\\' || i + 1 >= s.length()) {
                sb.append(c);
                continue;
            }
            char n = s.charAt(++i);
            switch (n) {
                case '/': sb.append('/'); break;
                case '"': sb.append('"'); break;
                case '\\': sb.append('\\'); break;
                case 'n': sb.append('\n'); break;
                case 'r': sb.append('\r'); break;
                case 't': sb.append('\t'); break;
                case 'b': sb.append('\b'); break;
                case 'f': sb.append('\f'); break;
                case 'u':
                    if (i + 4 < s.length()) {
                        try {
                            sb.append((char) Integer.parseInt(s.substring(i + 1, i + 5), 16));
                            i += 4;
                            break;
                        } catch (Throwable ignored) {
                            // 不是合法的 4 位十六进制转义，原样保留
                        }
                    }
                default:
                    sb.append(c).append(n);
            }
        }
        return sb.toString();
    }

    /** 按 JDOOOK 的 JD_COOKIE 分号写法拼接 */
    private static String assemble() {
        StringBuilder sb = new StringBuilder();
        sb.append("pt_key=").append(sFields.get(F_PT_KEY))
          .append(";pt_pin=").append(sFields.get(F_PT_PIN))
          .append(";User-Agent=").append(sFields.get(F_UA))
          .append(";uuid=").append(sFields.get(F_UUID))
          .append(";x-api-eid-token=").append(sFields.get(F_EID));
        // wg-sdk-token 按脚本才需要，有就带上
        if (sFields.containsKey(F_WG)) {
            sb.append(";wg-sdk-token=").append(sFields.get(F_WG));
        }
        sb.append(";d_brand=").append(sFields.get(F_BRAND))
          .append(";d_model=").append(sFields.get(F_MODEL))
          .append(";osVersion=").append(sFields.get(F_OS))
          .append(";build=").append(sFields.get(F_BUILD))
          .append(";clientVersion=").append(sFields.get(F_CLIENT));
        // 守护豆田定位（可选）
        if (sFields.containsKey(F_AREA)) {
            sb.append(";area=").append(sFields.get(F_AREA));
        }
        if (sFields.containsKey(F_LNG)) {
            sb.append(";longitude=").append(sFields.get(F_LNG));
        }
        if (sFields.containsKey(F_LAT)) {
            sb.append(";latitude=").append(sFields.get(F_LAT));
        }
        // 快递小哥 unionId（可选）
        if (sFields.containsKey(F_UNION)) {
            sb.append(";unionId=").append(sFields.get(F_UNION));
        }
        return sb.toString();
    }

    // ---------------------------------------------------------------- 输出

    private static void copyToClipboard(final String text) {
        final Context ctx = sAppContext;
        if (ctx == null) {
            log("没有拿到 Context，无法写剪贴板");
            return;
        }
        new Handler(Looper.getMainLooper()).post(new Runnable() {
            @Override
            public void run() {
                try {
                    ClipboardManager cm = (ClipboardManager)
                            ctx.getSystemService(Context.CLIPBOARD_SERVICE);
                    if (cm != null) {
                        cm.setPrimaryClip(ClipData.newPlainText("JD_COOKIE", text));
                    }
                    Toast.makeText(ctx, "JD_COOKIE已复制，可直接填入青龙变量", Toast.LENGTH_LONG).show();
                } catch (Throwable t) {
                    log("写剪贴板失败: " + t);
                }
            }
        });
    }

    // ---------------------------------------------------------------- 日志（悬浮窗内可看可复制）

    private static void log(String msg) {
        XposedBridge.log(TAG + ": " + msg);
        try {
            String line = new SimpleDateFormat("HH:mm:ss", Locale.US)
                    .format(new Date()) + " " + sProcTag + " " + msg;
            synchronized (sLogLock) {
                sLogBuf.addLast(line);
                while (sLogBuf.size() > 400) {
                    sLogBuf.removeFirst();
                }
            }
            appendLogFile(line);
        } catch (Throwable ignored) {
            // 日志自身不允许影响主流程
        }
    }

    /** 追加到共享日志文件（所有进程共写，悬浮窗点开可看） */
    private static void appendLogFile(String line) {
        FileOutputStream fos = null;
        try {
            Context ctx = sAppContext;
            if (ctx == null) return;
            File f = new File(ctx.getFilesDir(), "joyenvcopy.log");
            if (f.length() > 512 * 1024) {
                // 超过 512KB 重新记，避免无限膨胀
                f.delete();
            }
            fos = new FileOutputStream(f, true);
            fos.write((line + "\n").getBytes("UTF-8"));
        } catch (Throwable ignored) {
        } finally {
            if (fos != null) {
                try {
                    fos.close();
                } catch (Throwable ignored) {
                }
            }
        }
    }

    /** 读共享日志文件的最后 300 行（含其它进程写的） */
    private static String readLogFile() {
        FileInputStream fis = null;
        try {
            Context ctx = sAppContext;
            if (ctx == null) return "";
            File f = new File(ctx.getFilesDir(), "joyenvcopy.log");
            if (!f.exists()) return "";
            java.io.ByteArrayOutputStream bos = new java.io.ByteArrayOutputStream();
            fis = new FileInputStream(f);
            byte[] buf = new byte[8192];
            int n;
            while ((n = fis.read(buf)) > 0) {
                bos.write(buf, 0, n);
            }
            String all = new String(bos.toByteArray(), "UTF-8");
            String[] lines = all.split("\n");
            int from = Math.max(0, lines.length - 300);
            StringBuilder sb = new StringBuilder();
            for (int i = from; i < lines.length; i++) {
                sb.append(lines[i]).append('\n');
            }
            return sb.toString();
        } catch (Throwable t) {
            return "读日志失败: " + t;
        } finally {
            if (fis != null) {
                try {
                    fis.close();
                } catch (Throwable ignored) {
                }
            }
        }
    }

    /** UA 诊断用的摘要（截断，避免日志过长） */
    private static String brief(Object s) {
        if (s == null) return "null";
        String v = String.valueOf(s);
        return "len=" + v.length() + " " + v.substring(0, Math.min(60, v.length()));
    }

    /**
     * 日志面板（点悬浮窗弹出）：可滚动查看 + 一键复制到剪贴板。
     * 也是普通 overlay 窗口，用京东自身的悬浮窗权限。
     */
    private static void openLogPanel() {
        final Context ctx = sAppContext;
        final WindowManager wm = sWm;
        if (ctx == null || wm == null) {
            log("无法打开日志面板：缺少 Context 或 WindowManager");
            return;
        }
        new Handler(Looper.getMainLooper()).post(new Runnable() {
            @Override
            public void run() {
                if (sLogPanelView != null) {
                    // 已打开，先关掉再开（刷新内容）
                    try {
                        sWm.removeView(sLogPanelView);
                    } catch (Throwable ignored) {
                    }
                    sLogPanelView = null;
                }
                try {
                    LinearLayout root = new LinearLayout(ctx);
                    root.setOrientation(LinearLayout.VERTICAL);
                    root.setBackgroundColor(0xEE1E1E1E);
                    root.setPadding(24, 18, 24, 18);

                    // 标题行：标题 + 复制 + 关闭
                    LinearLayout header = new LinearLayout(ctx);
                    header.setOrientation(LinearLayout.HORIZONTAL);
                    TextView title = new TextView(ctx);
                    title.setText("JoyEnvCopy 日志");
                    title.setTextColor(0xFFFFFFFF);
                    title.setTextSize(12);
                    header.addView(title, new LinearLayout.LayoutParams(
                            0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f));
                    Button copyBtn = new Button(ctx);
                    copyBtn.setText("复制");
                    copyBtn.setTextSize(11);
                    header.addView(copyBtn, new LinearLayout.LayoutParams(
                            LinearLayout.LayoutParams.WRAP_CONTENT,
                            LinearLayout.LayoutParams.WRAP_CONTENT));
                    Button closeBtn = new Button(ctx);
                    closeBtn.setText("关闭");
                    closeBtn.setTextSize(11);
                    header.addView(closeBtn, new LinearLayout.LayoutParams(
                            LinearLayout.LayoutParams.WRAP_CONTENT,
                            LinearLayout.LayoutParams.WRAP_CONTENT));
                    root.addView(header, new LinearLayout.LayoutParams(
                            LinearLayout.LayoutParams.MATCH_PARENT,
                            LinearLayout.LayoutParams.WRAP_CONTENT));

                    // 内容区
                    ScrollView sv = new ScrollView(ctx);
                    final TextView content = new TextView(ctx);
                    content.setText(readLogFile());
                    content.setTextColor(0xFFDDDDDD);
                    content.setTextSize(9);
                    content.setTypeface(Typeface.MONOSPACE);
                    sv.addView(content, new ViewGroup.LayoutParams(
                            ViewGroup.LayoutParams.MATCH_PARENT,
                            ViewGroup.LayoutParams.WRAP_CONTENT));
                    root.addView(sv, new LinearLayout.LayoutParams(
                            LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f));

                    copyBtn.setOnClickListener(new View.OnClickListener() {
                        @Override
                        public void onClick(View v) {
                            try {
                                copyToClipboard(content.getText().toString());
                                Toast.makeText(ctx, "日志已复制", Toast.LENGTH_SHORT).show();
                            } catch (Throwable t) {
                                log("复制日志失败: " + t);
                            }
                        }
                    });
                    closeBtn.setOnClickListener(new View.OnClickListener() {
                        @Override
                        public void onClick(View v) {
                            try {
                                if (sWm != null && sLogPanelView != null) {
                                    sWm.removeView(sLogPanelView);
                                }
                            } catch (Throwable ignored) {
                            }
                            sLogPanelView = null;
                        }
                    });

                    DisplayMetrics dm = ctx.getResources().getDisplayMetrics();
                    WindowManager.LayoutParams plp = new WindowManager.LayoutParams();
                    plp.width = (int) (dm.widthPixels * 0.9);
                    plp.height = (int) (dm.heightPixels * 0.65);
                    plp.type = Build.VERSION.SDK_INT >= Build.VERSION_CODES.O
                            ? WindowManager.LayoutParams.TYPE_APPLICATION_OVERLAY
                            : WindowManager.LayoutParams.TYPE_PHONE;
                    plp.flags = WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE;
                    plp.format = PixelFormat.TRANSLUCENT;
                    plp.gravity = Gravity.CENTER;
                    plp.windowAnimations = 0;

                    wm.addView(root, plp);
                    sLogPanelView = root;
                } catch (Throwable t) {
                    log("打开日志面板失败: " + t);
                }
            }
        });
    }
}
