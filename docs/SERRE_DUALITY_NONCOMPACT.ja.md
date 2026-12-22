# III.2.132　任意の正則ベクトル束に対する Serre 双対性

`import ANNS.ChapterIII.SerreDualityNoncompact`。名前空間 `ANNS.ChapterIII.SupportDuality`。原文の (v) と (vi) を展開した例まで [SerreDualityNoncompact.lean](../Examples/SerreDualityNoncompact.lean) にあります。

## 定理の使い分け

* `theorem_2_132_manifold P d h t` は第二可算な Hausdorff 複素多様体で直接使えます。σ コンパクト性を内部で証明します。
* `theorem_2_132_bundle P d h t` は純 n 次元の Hausdorff、σ コンパクトな複素多様体、正則ベクトル束の表示 P と次数範囲 p ≤ n、q ≤ n を取ります。双対束と双対枠、Borel 構造、計量、被覆、コンパクト排出を内部で選びます。
* `theorem_2_132 B g C D L h t` は双対枠 B、計量 g、被覆 C、D、排出 L を指定した形です。相補次数がすでに p+k=n、q+l=n の形で与えられている場合は `serre_duality` が使えます。
* `SerreDuality` の第1成分は二つの連続全射、第2成分は六条件の同値です。通常側とコンパクト台側は商位相、連続双対は強位相です。条件 (v) は `CurrentImage`、(vi) は `TestImage` です。`six_top` は q=n、l=0 のときも負次数の零空間という規約で処理します。閉値域や Kähler 計量は仮定しません。

## 比較写像

`lfCurrentEquiv` と `globalCurrentEquiv` は座標で定義したカレントと連続双対を比較します。符号付き転置則から `dualLFToCurrent` と `dualGlobalToCurrent` を得ます。正則束の値を持つ形式の積分対が誘導する写像を、交換符号と密度の係数を含めて代表元で比較し、`ordinaryCurrent_bijective` と `supportedCurrent_bijective` を証明します。これで [商位相と強双対](SERRE_DUAL_TOPOLOGY.ja.md) の `six_of_currents` の比較仮定がすべて充足されます。

`pairing_metric`、`iota_change`、`iotaC_change` と `currentOnLF_change` は、計量、両被覆、コンパクト排出を取り替えても対と各写像が一致することを表します。

Oka 接続第151–160分冊、計 49 モジュールを採用しました。[接続台帳](oka-connections.json) と [依存検査](../Verification/SerreDualityNoncompactAudit.lean) を参照してください。ANNS v1.2 pp.479–481、定義 III.2.115、III.2.116・121、[Se1, §3]、[Oh5, §1.4.3, Theorem 1.33]。
