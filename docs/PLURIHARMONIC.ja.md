# III.2.75–77　多重調和関数と二つの計量

ANNS v1.2 pp.444–445。入口は `import ANNS.ChapterIII.PluriharmonicFunctions`。
[利用例](../Examples/PluriharmonicFunctions.lean) と [依存検査](../Verification/PluriharmonicFunctionsAudit.lean)。

## どの主張を使うか

|原文|Lean の入口|内容|
|---|---|---|
|定義 III.2.75|`ComplexGeometry.Atlas.definition_2_75`|任意の許容座標で C² かつ複素 Hessian が零|
|定義直後|`Atlas.pluri_ddc`、`Atlas.pluri_parts`|ddᶜ による判定、実部と虚部への分解|
|例 III.2.76|`Pluriharmonic.Metrics.hodge_harmonic`、`not_pluriharmonic`|Euclid 計量で調和な関数が多重調和とは限らない|
|同じ例の後半|`Pluriharmonic.Metrics.example_2_76`、`native_lap`|共形計量での Re z¹ の Laplacian|
|命題 III.2.77|`Atlas.proposition_2_77`、`proposition_2_77_complex`|連結開近傍上の正則実部表示、正則・反正則分解|
|一意性と滑らかさ|`Atlas.imaginary_unique`、`Atlas.PluriharmonicOn.smooth`、`Atlas.Pure.pluri_smooth`|純虚定数の一意性、各座標と固定次元の多様体での C∞ 性|

先頭の名前空間は `ANNS.ChapterIII`。以降の `Atlas` は `ComplexGeometry.Atlas`。座標領域では `Pluriharmonic.At` と `On` を使う。実数値は複素数に埋め込む。定義には開集合の外での値への制約がない。

## 計量の選択

`Metrics.join n` は実部を先に、虚部を後に並べた実座標を ℂⁿ に移す。Lean での座標番号は 0 から始まる。`hodge_trace` は I.8.59 の d†d と III.1.11 の −4 tr H を任意の次元で照合する。例の h は Hessian が diag(1,−1) である。

共形計量は `conformal` として接束上に構成した。利用時は `attribute [local instance] ANNS.ChapterIII.Pluriharmonic.Metrics.bundle` とする。`native_density` は体積密度 e^(4x¹)、`native_operator` は I.8.66 のチャート作用素との等式、`green_identity` はコンパクトな台を持つ任意の滑らかな実関数との部分積分を与える。`native_lap` の値は −2e^(−2x¹)。`linear_pull` はこの実関数と Re z¹ を座標変換で結ぶ。

## 証明の依存関係

`At.closed` で ∂h の閉性を計算し、凸開集合の原始関数には mathlib の `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric` を使う。その実微分が複素線形なので、`Oka.Cauchy.analyticOnNhd_of_differentiableOn` で原始関数の正則性が従う。本文に現れる偏微分係数の正則性も `analytic_coefficients` で III.1.18 に接続した。大域化と周期については [III.2.78–79](PLURIHARMONIC_OBSTRUCTION.ja.md) を参照。
