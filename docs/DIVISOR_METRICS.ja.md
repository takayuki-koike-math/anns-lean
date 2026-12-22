# III.2.139・140　因子カレントと実第一 Chern 類

原文は ANNS v1.2 pp.486–487 です。[利用例](../Examples/DivisorMetrics.lean) では `import ANNS.ChapterIII.DivisorMetrics` と `open ANNS.ChapterIII.ComplexGeometry.DivisorMetric` を使います。`D` は `Weil.Divisor A.object`、`g` は `(divisorBundle D).data.Metric` です。

## 符号のある因子と式 (195)

* `parts` は III.2.67 で構成した正負の方程式の商を III.2.65 の Cartier 因子と同定します。`canonical_ratio` は (165) の有理型切断を読み、`canonical_read` は分子・分母の正則係数の商を与えます。`representative` は極での値を含む全域関数です。極における値を解析的な評価には使いません。
* `logD_integrable` はすべての座標表示で対数ノルムが局所可積分であることを与えます。`signed_ae` で分子と分母の対数および計量の重みの差に帰着します。`metricD_equiv` は補助計量を変えても重みがほとんど至る所で一致することです。
* `formula_195 D g r q C K ht u` は III.2.98 の積分カレント `ht` を III.2.99 と同じ向きのテストで評価します。`u` は正負の成分の任意の局所方程式の組です。`covers` で各点にそのような表示があり、`formula_unique` はすべての方向での作用による係数の一意性です。重複度は `split_current` と `LocalFormula.OnChart.matches` で扱います。
* `intrinsicD` は下記の大域的な閉カレントです。`intrinsic_exact` で正規化曲率との差が一つの大域的な dᶜ log |σ|² の外微分に等しくなります。`intrinsic_class` はこのカレントの類が実第一 Chern 類の像 `imageD D` であることです。`lemma_2_139` が上記をまとめます。

## 滑らかな形式からカレントへ

`ANNS.ChapterIII.ComplexGeometry.CurrentDR` は束の表示を座標の添字に使います。係数はスカラーで、枠の遷移行列は掛かりません。`space` で座標変換に整合する全次数 k のカレントを取り、`differential` と `square` から閉カレントの完全カレントによる商 `Cohomology` を定めます。空の重なりでは座標次元が違ってもよい定義です。

II.3.82 の滑らかな形式をカレントとして読む写像を、III.2.22 と同じ実 de Rham 商から `comparison` として構成しました。`smoothChern_read` は (149) と d, dᶜ の可換性で局所係数を照合します。`class_singular` は任意の III.2.112 の特異計量について類の等式を与えます。ここで必要なのは写像と等式であり、この表示で比較写像が同型となることまでは主張しません。

## 有効因子と外部入力の範囲

`example_2_140` は `effective_of_weil` で有効な Weil 因子に適用できます。`normalized_off` と `fiber_off` が台の外の内積です。`weight_ae` と `psh_value` はほとんど至る所の重みとその多重劣調和代表を区別します。`reference_independent`、`positive`、`reads_singular` により補助計量からの独立性、半正値性、積分カレントとの一致が得られます。

* `lemma_2_139`、`formula_195`、`example_2_140` は、積分カレントの照合箇所で III.2.98 の定義を満たす対象を引数に取ります。特異点解消は使いません。
* `lemma_2_139_small` は次元 1 以下で存在と一意性を含みます。`with_sources` では非零成分ごとの積分用の表示で足ります。
* `general_existence` は特異点解消を使う旧経路です。任意次元での `lemma_2_139_direct` と `formula_195_direct` は [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) によりこの仮定を除いています。
