# III.2.85　狭義多重劣調和性

ANNS v1.2 pp.448–449。入口は `import ANNS.ChapterIII.StrictPlurisubharmonic`。
[最小例](../Examples/StrictPlurisubharmonic.lean) と [依存検査](../Verification/StrictPlurisubharmonicAudit.lean)。

以下の名前は `ANNS.ChapterIII` からの相対名。多様体では `ComplexGeometry.Atlas`、座標領域では `Plurisubharmonic` にある。

## どの判定を使うか

|仮定・目的|定理|
|---|---|
|各点のある座標で ε > 0 と二次下界を与える| `Atlas.definition_2_85` |
|別の座標に移す、正則はめ込みで引き戻す| `Atlas.strict_chart_iff`、`Atlas.StrictPshOn.comp` |
|開集合内のコンパクト台の実摂動で判定する| `Atlas.strict_perturb_iff` |
|次元一定で mathlib の実 `ContMDiff` を使う| `Atlas.Pure.realCOn_iff`、`Atlas.Pure.strict_perturb_iff` |
|C² の関数で正定値性を検査する| `Atlas.strict_hessian`、`Strict.strict_iff`、`Strict.strict_form` |

`Strict.StrictAt` は座標の二乗和を ε 倍して引いた関数に III.2.80 を課す。−∞ を含む拡張実数は `WithBot ℝ` で表す。ε は点ごとに選ぶ。滑らかな摂動については Mini-Exercise I.3.3(i) から局所的な一様評価を得て、台のコンパクト性と積空間の tube lemma で一つの許容幅を取る。逆向きでは Hausdorff 性を使い、任意の指定開集合の中に台をもつ `Atlas.smooth_cutoff` で局所座標の二乗和を延長する。

## 凸関数との合成

* `Jensen.real_comp` と `Atlas.psh_convex_real` は有限個の実数値入力を扱う。各入力を共通の下限で切り、円周パラメータの集合平均へ mathlib の `ConvexOn.map_set_average_le` を適用する。最後に減少極限を取る。`Jensen.extend_limit` と `Atlas.PshOn.convex_scalar` は −∞ を許す一変数の場合を与える。
* `Chain.scalar_matrix` と `Chain.multi_matrix` は p.449 の二つの行列等式。行列 `jac` の第 ℓ 行は ∂ϕℓ の成分であり、最後の項は転置行列、実 Hessian の複素化、成分ごとの共役行列の順で掛ける。実 Hessian は第 I 章の `HessianCoordinateChange.bilinear` を使用する。
* `Chain.psh_multi` と `Chain.strict_multi` は値域を含む凸開集合上で適用できる。`Chain.example_4_8` は三つの区間条件、`Chain.example_4_9` は滑らかな最大値の平行移動則、`Chain.mini_4_10` は対数指数和の正の偏微分を使う。`Chain.constant_counterexample` は正の次元で内側を定数にした例。
* 実管状領域では `Chain.tube_hessian` が係数 1/4 を、`Chain.tube_convex` と `Chain.tube_strict` が凸性と局所狭義凸性の同値を与える。`Fin m → ℝ` の標準ノルムに対する I.4.7(ii) の必要方向は一つの座標の二乗をテストにして補った。`Chain.strict_potential` は各実部が多重調和でも log(1 + ∑ exp(Re zⱼ)) が狭義多重劣調和になる例を次元 0 も含めて示す。

この範囲で追加の外部入力はない。
