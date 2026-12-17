# Chapter III §1 · Formulas and text passages

[Chapter III](CHAPTER_III.md) · [第III章](CHAPTER_III.ja.md) · [Numbered entries](CHAPTER_III_LOOKUP.en.md)

Parentheses refer to printed formulas. P denotes the first printed page of a passage.
These 14 references are separate from the 45 numbered entries. Choose a page to read the notes or expand a list to open a declaration.

丸括弧は式番号、P は本文の開始ページです。§1 の番号付き45項目とは別に、14か所の該当ページと宣言を示します。

```sh
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 2
python3 scripts/lookup.py III.1.P369 --lean --all
```

## III.1.(120) · Cauchy integral formula and estimates for multi-indices

[多重指数の Cauchy 積分公式と評価 · p. 363](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=381)

閉多重円板の近傍で正則な関数の反復円周積分。内部の任意の点で偏微分を表し、中心で各半径と階乗を保つ。零次・零次元と微分順序の交換を含む。

<details>
<summary>15 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Polydisc.formula_120`](../ANNS/ChapterIII/PolydiscEstimate.lean#L76)
- [`ANNS.ChapterIII.Polydisc.cauchy_estimate`](../ANNS/ChapterIII/PolydiscEstimate.lean#L60)
- [`ANNS.ChapterIII.Polydisc.mixed_estimate`](../ANNS/ChapterIII/PolydiscEstimate.lean#L31)
- [`ANNS.ChapterIII.Polydisc.nested`](../ANNS/ChapterIII/PolydiscIntegral.lean#L47)
- [`ANNS.ChapterIII.Polydisc.cauchy_formula`](../ANNS/ChapterIII/PolydiscIntegral.lean#L90)
- [`ANNS.ChapterIII.Polydisc.cauchy_derivatives`](../ANNS/ChapterIII/PolydiscIntegral.lean#L84)
- [`ANNS.ChapterIII.Polydisc.openBox`](../ANNS/ChapterIII/PolydiscIntegral.lean#L30)
- [`ANNS.ChapterIII.Polydisc.closedBox`](../ANNS/ChapterIII/PolydiscIntegral.lean#L29)
- [`ANNS.ChapterIII.Polydisc.coordD`](../ANNS/ChapterIII/CoordinatePartial.lean#L31)
- [`ANNS.ChapterIII.Polydisc.mixedD`](../ANNS/ChapterIII/CoordinatePartial.lean#L33)
- [`ANNS.ChapterIII.Polydisc.multiD`](../ANNS/ChapterIII/CoordinatePartial.lean#L38)
- [`ANNS.ChapterIII.Polydisc.iterated_slot`](../ANNS/ChapterIII/CoordinatePartial.lean#L68)
- [`ANNS.ChapterIII.Polydisc.mixed_perm`](../ANNS/ChapterIII/CoordinateCommute.lean#L66)
- [`ANNS.ChapterIII.Polydisc.partialZ`](../ANNS/ChapterIII/WirtingerPartials.lean#L35)
- [`ANNS.ChapterIII.Polydisc.partial_eq`](../ANNS/ChapterIII/WirtingerPartials.lean#L57)

</details>

## III.1.(121) · The Wirtinger chain rule in the holomorphic direction

[実微分の複素化と Wirtinger 連鎖律の正則方向 · p. 367](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=385)

実微分可能な多変数写像の合成で、正則方向の偏微分を二項の和として計算。実接ベクトルとの照合、正則写像での型の保存。

<details>
<summary>12 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Jacobian.formula_121`](../ANNS/ChapterIII/ChainCoordinates.lean#L53)
- [`ANNS.ChapterIII.Jacobian.chain_real`](../ANNS/ChapterIII/ChainCoordinates.lean#L39)
- [`ANNS.ChapterIII.Jacobian.expansion`](../ANNS/ChapterIII/ChainCoordinates.lean#L32)
- [`ANNS.ChapterIII.Jacobian.zPart`](../ANNS/ChapterIII/ComplexifiedJacobian.lean#L27)
- [`ANNS.ChapterIII.Jacobian.barPart`](../ANNS/ChapterIII/ComplexifiedJacobian.lean#L30)
- [`ANNS.ChapterIII.Jacobian.complexified`](../ANNS/ChapterIII/ComplexifiedJacobian.lean#L70)
- [`ANNS.ChapterIII.Jacobian.complexified_real`](../ANNS/ChapterIII/ComplexifiedJacobian.lean#L83)
- [`ANNS.ChapterIII.Jacobian.complexified_z`](../ANNS/ChapterIII/TangentJacobian.lean#L27)
- [`ANNS.ChapterIII.Jacobian.complexified_bar`](../ANNS/ChapterIII/TangentJacobian.lean#L32)
- [`ANNS.ChapterIII.Jacobian.complexified_hol_z`](../ANNS/ChapterIII/TangentJacobian.lean#L37)
- [`ANNS.ChapterIII.Jacobian.complexified_hol_bar`](../ANNS/ChapterIII/TangentJacobian.lean#L43)
- [`ANNS.ChapterIII.Jacobian.preserves_types`](../ANNS/ChapterIII/TangentJacobian.lean#L67)

</details>

## III.1.(122) · The Wirtinger chain rule in the antiholomorphic direction

[Wirtinger 連鎖律の反正則方向 · p. 367](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=385)

実微分可能性だけを使い、共役成分の反正則偏微分も含めて計算。

<details>
<summary>4 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Jacobian.formula_122`](../ANNS/ChapterIII/ChainCoordinates.lean#L64)
- [`ANNS.ChapterIII.Jacobian.Db_scale`](../ANNS/ChapterIII/ChainCoordinates.lean#L29)
- [`ANNS.ChapterIII.Jacobian.barPart_hol`](../ANNS/ChapterIII/ComplexifiedJacobian.lean#L37)
- [`ANNS.ChapterIII.Jacobian.zPart_hol`](../ANNS/ChapterIII/ComplexifiedJacobian.lean#L33)

</details>

## III.1.(123) · Real-time local flow of a holomorphic vector field

[正則ベクトル場の実時間局所流 · p. 368](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=386)

滑らかな局所流の存在、初期条件、成分ごとの発展式、各時刻の正則性と負の時刻による逆写像。時間と初期値の混合微分を交換し、反正則成分の消滅を変分方程式の一意性から導く。

<details>
<summary>11 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Flow.formula_123`](../ANNS/ChapterIII/FlowEquation.lean#L33)
- [`ANNS.ChapterIII.Flow.real_field`](../ANNS/ChapterIII/FlowEquation.lean#L25)
- [`ANNS.ChapterIII.Flow.analytic_slice`](../ANNS/ChapterIII/FlowHolomorphic.lean#L83)
- [`ANNS.ChapterIII.Flow.barPart_zero`](../ANNS/ChapterIII/FlowHolomorphic.lean#L73)
- [`ANNS.ChapterIII.Flow.B_zero`](../ANNS/ChapterIII/FlowHolomorphic.lean#L48)
- [`ANNS.ChapterIII.Flow.lifted`](../ANNS/ChapterIII/FlowHolomorphic.lean#L32)
- [`ANNS.ChapterIII.Flow.B`](../ANNS/ChapterIII/FlowVariation.lean#L54)
- [`ANNS.ChapterIII.Flow.variation_B`](../ANNS/ChapterIII/FlowVariation.lean#L58)
- [`ANNS.ChapterIII.Flow.variation`](../ANNS/ChapterIII/FlowVariation.lean#L38)
- [`ANNS.ChapterIII.Flow.initial_B`](../ANNS/ChapterIII/FlowVariation.lean#L66)
- [`ANNS.ChapterIII.Flow.mixed_deriv`](../ANNS/ChapterIII/FlowMixed.lean#L35)

</details>

## III.1.(124) · Real and complex Jacobian determinants

[実ヤコビアンと複素ヤコビアン · p. 370](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=388)

正則写像で実微分の行列式は複素微分の行列式の絶対値の二乗。正則局所同型は向きを保つ。

<details>
<summary>7 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Jacobian.formula_124`](../ANNS/ChapterIII/HolomorphicJacobian.lean#L57)
- [`ANNS.ChapterIII.Jacobian.hol`](../ANNS/ChapterIII/HolomorphicJacobian.lean#L30)
- [`ANNS.ChapterIII.Jacobian.hol_apply`](../ANNS/ChapterIII/HolomorphicJacobian.lean#L33)
- [`ANNS.ChapterIII.Jacobian.hol_coord`](../ANNS/ChapterIII/HolomorphicJacobian.lean#L36)
- [`ANNS.ChapterIII.Jacobian.hol_mulVec`](../ANNS/ChapterIII/HolomorphicJacobian.lean#L41)
- [`ANNS.ChapterIII.Jacobian.hol_comp`](../ANNS/ChapterIII/HolomorphicJacobian.lean#L44)
- [`ANNS.ChapterIII.Jacobian.positive_det`](../ANNS/ChapterIII/HolomorphicJacobian.lean#L63)

</details>

## III.1.(125) · Pullback of forms and currents, bidegrees and differential operators

[双次数と実性、∂・∂̄・dᶜ・ddᶜ と引き戻し · p. 373](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=391)

滑らかな形式は任意の次元間の正則写像に対して証明。テスト形式では双正則写像、カレントでは原文どおり同じ周囲次元の双正則写像を使う。一般の混合次数でも可。

<details>
<summary>36 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Bidegree.Substitution.formula_125`](../ANNS/ChapterIII/PullDolbeault.lean#L58)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm_d`](../ANNS/ChapterIII/PullDolbeault.lean#L71)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm_dc`](../ANNS/ChapterIII/PullDolbeault.lean#L75)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm_ddc`](../ANNS/ChapterIII/PullDolbeault.lean#L79)
- [`ANNS.ChapterIII.Bidegree.Substitution`](../ANNS/ChapterIII/AnalyticSubstitution.lean#L72)
- [`ANNS.ChapterIII.Bidegree.from_chart`](../ANNS/ChapterIII/AnalyticSubstitution.lean#L76)
- [`ANNS.ChapterIII.Bidegree.evaluate_ext`](../ANNS/ChapterIII/AnalyticSubstitution.lean#L39)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm`](../ANNS/ChapterIII/SmoothExteriorPull.lean#L58)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm_apply`](../ANNS/ChapterIII/SmoothExteriorPull.lean#L61)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm_type`](../ANNS/ChapterIII/SmoothExteriorPull.lean#L65)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm_bar`](../ANNS/ChapterIII/SmoothExteriorPull.lean#L71)
- [`ANNS.ChapterIII.Bidegree.Substitution.pullForm_trans`](../ANNS/ChapterIII/SmoothExteriorPull.lean#L83)
- [`ANNS.ChapterIII.Bidegree.pullForm_cancel`](../ANNS/ChapterIII/SmoothExteriorPull.lean#L94)
- [`ANNS.ChapterIII.Bidegree.pullForm_iff`](../ANNS/ChapterIII/SmoothExteriorPull.lean#L101)
- [`ANNS.ChapterIII.Bidegree.pullTest`](../ANNS/ChapterIII/TestFormPull.lean#L50)
- [`ANNS.ChapterIII.Bidegree.pullTest_apply`](../ANNS/ChapterIII/TestFormPull.lean#L57)
- [`ANNS.ChapterIII.Bidegree.include_pullTest`](../ANNS/ChapterIII/TestFormPull.lean#L53)
- [`ANNS.ChapterIII.Bidegree.pullTest_type`](../ANNS/ChapterIII/TestFormPull.lean#L61)
- [`ANNS.ChapterIII.Bidegree.pullTest_cancel`](../ANNS/ChapterIII/TestFormPull.lean#L65)
- [`ANNS.ChapterIII.Bidegree.formula_125_tests`](../ANNS/ChapterIII/TestFormPull.lean#L70)
- [`ANNS.ChapterIII.Bidegree.formula_125_currents`](../ANNS/ChapterIII/CurrentDolbeault.lean#L38)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_d`](../ANNS/ChapterIII/CurrentDolbeault.lean#L48)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_dc`](../ANNS/ChapterIII/CurrentDolbeault.lean#L53)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_ddc`](../ANNS/ChapterIII/CurrentDolbeault.lean#L58)
- [`ANNS.ChapterIII.Bidegree.pullTest_dc`](../ANNS/ChapterIII/CurrentDolbeault.lean#L63)
- [`ANNS.ChapterIII.Bidegree.pullTest_ddc`](../ANNS/ChapterIII/CurrentDolbeault.lean#L67)
- [`ANNS.ChapterIII.Bidegree.action_derivative`](../ANNS/ChapterIII/TransposeDolbeault.lean#L53)
- [`ANNS.ChapterIII.Bidegree.formula_125_homogeneous`](../ANNS/ChapterIII/TransposeDolbeault.lean#L69)
- [`ANNS.ChapterIII.Bidegree.Substitution.partial_scalarMap`](../ANNS/ChapterIII/ScalarChain.lean#L40)
- [`ANNS.ChapterIII.Bidegree.Substitution.entry_apply`](../ANNS/ChapterIII/JacobianEntries.lean#L58)
- [`ANNS.ChapterIII.Bidegree.Substitution.entry_closed`](../ANNS/ChapterIII/JacobianEntries.lean#L83)
- [`ANNS.ChapterIII.Bidegree.Substitution.d_wedgeRow`](../ANNS/ChapterIII/JacobianWedgeClosed.lean#L62)
- [`ANNS.ChapterIII.Bidegree.back`](../ANNS/ChapterIII/CovectorPull.lean#L30)
- [`ANNS.ChapterIII.Bidegree.back_bar`](../ANNS/ChapterIII/CovectorPull.lean#L75)
- [`ANNS.ChapterIII.Bidegree.back_mul`](../ANNS/ChapterIII/CovectorPull.lean#L59)
- [`ANNS.ChapterIII.Bidegree.back_one`](../ANNS/ChapterIII/CovectorPull.lean#L48)

</details>

## III.1.(126) · Coefficients, rank, inertia and closedness of (1,1)-forms

[(1,1) 形式の係数、階数、慣性指数と閉性 · p. 374](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=392)

第一変数線形の行列、外積代数、実接空間上の交代形式の三表示を照合。一般可逆行列では正・負・零の個数と階数を比較する。

<details>
<summary>21 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.NormalCoordinates.formula_126`](../ANNS/ChapterIII/MetricInvariants.lean#L48)
- [`ANNS.ChapterIII.NormalCoordinates.SameInvariants`](../ANNS/ChapterIII/MetricInvariants.lean#L35)
- [`ANNS.ChapterIII.NormalCoordinates.same_of_invertible`](../ANNS/ChapterIII/MetricInvariants.lean#L43)
- [`ANNS.ChapterIII.NormalCoordinates.metric_invariants`](../ANNS/ChapterIII/MetricInvariants.lean#L52)
- [`ANNS.ChapterIII.Bidegree.back_oneOne`](../ANNS/ChapterIII/MetricExteriorAgreement.lean#L49)
- [`ANNS.ChapterIII.Bidegree.realize11_back`](../ANNS/ChapterIII/MetricExteriorAgreement.lean#L64)
- [`ANNS.ChapterIII.Sylvester.positive_index`](../ANNS/ChapterIII/InertiaCongruence.lean#L38)
- [`ANNS.ChapterIII.Sylvester.total`](../ANNS/ChapterIII/InertiaCongruence.lean#L60)
- [`ANNS.ChapterIII.Sylvester.congruence`](../ANNS/ChapterIII/InertiaCongruence.lean#L72)
- [`ANNS.ChapterIII.Sylvester.inertia_pull`](../ANNS/ChapterIII/MatrixInertia.lean#L38)
- [`ANNS.ChapterIII.Sylvester.rank_pull`](../ANNS/ChapterIII/MatrixInertia.lean#L44)
- [`ANNS.ChapterIII.Sylvester.posDef_pull`](../ANNS/ChapterIII/MatrixInertia.lean#L49)
- [`ANNS.ChapterIII.Sylvester.posSemidef_pull`](../ANNS/ChapterIII/MatrixInertia.lean#L54)
- [`ANNS.ChapterIII.Sylvester.zero_pull`](../ANNS/ChapterIII/MatrixInertia.lean#L59)
- [`ANNS.ChapterIII.NormalCoordinates.exterior_pull`](../ANNS/ChapterIII/ExteriorMetricPull.lean#L31)
- [`ANNS.ChapterIII.NormalCoordinates.closed_pull_iff`](../ANNS/ChapterIII/ExteriorMetricPull.lean#L40)
- [`ANNS.ChapterIII.NormalCoordinates.affine_biholomorphic`](../ANNS/ChapterIII/NormalCharts.lean#L33)
- [`ANNS.ChapterIII.NormalCoordinates.unitary_chart`](../ANNS/ChapterIII/NormalCharts.lean#L48)
- [`ANNS.ChapterIII.NormalCoordinates.polynomial_biholomorphic`](../ANNS/ChapterIII/NormalCharts.lean#L52)
- [`ANNS.ChapterIII.NormalCoordinates.coordinates_closed`](../ANNS/ChapterIII/NormalCharts.lean#L59)
- [`ANNS.ChapterIII.NormalCoordinates.adapted_chart`](../ANNS/ChapterIII/NormalCharts.lean#L70)

</details>

## III.1.(127) · Transformation of the complex Hessian under holomorphic maps

[非線形正則写像に対する複素 Hessian の変換 · p. 374](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=392)

任意の次元間で正則写像と実 C² 級複素数値関数の合成を扱う。双正則写像と実数値関数では階数・慣性指数・正値・半正値・零を照合。

<details>
<summary>4 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Levi.formula_127`](../ANNS/ChapterIII/LeviComposition.lean#L80)
- [`ANNS.ChapterIII.Levi.levi_comp`](../ANNS/ChapterIII/LeviComposition.lean#L56)
- [`ANNS.ChapterIII.Levi.Db_chain`](../ANNS/ChapterIII/LeviComposition.lean#L29)
- [`ANNS.ChapterIII.NormalCoordinates.hessian_invariants`](../ANNS/ChapterIII/MetricInvariants.lean#L57)

</details>

## III.1.(128) · Coordinate invariance of the tangent space and the Levi form

[実超曲面の接空間と Levi 形式の座標不変性 · p. 375](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=393)

両側の任意の正規直交接フレームを一般可逆行列で比較する。別の定義関数を選んでも階数は不変。同じ側の符号規約では慣性指数も不変。集合全体の Levi 平坦性を含む。

<details>
<summary>12 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Hypersurface.formula_128`](../ANNS/ChapterIII/HypersurfacePull.lean#L71)
- [`ANNS.ChapterIII.Hypersurface.defining_pull`](../ANNS/ChapterIII/HypersurfacePull.lean#L53)
- [`ANNS.ChapterIII.Hypersurface.tangent_pull_iff`](../ANNS/ChapterIII/HypersurfacePull.lean#L32)
- [`ANNS.ChapterIII.Hypersurface.tangent_image`](../ANNS/ChapterIII/HypersurfacePull.lean#L39)
- [`ANNS.ChapterIII.Hypersurface.flatAt_pull`](../ANNS/ChapterIII/HypersurfacePull.lean#L76)
- [`ANNS.ChapterIII.Hypersurface.transition_pull`](../ANNS/ChapterIII/TangentTransition.lean#L32)
- [`ANNS.ChapterIII.Hypersurface.gram_comp`](../ANNS/ChapterIII/TangentTransition.lean#L52)
- [`ANNS.ChapterIII.Hypersurface.gram_transition`](../ANNS/ChapterIII/TangentTransition.lean#L59)
- [`ANNS.ChapterIII.Hypersurface.invariants_pull`](../ANNS/ChapterIII/ChartInertia.lean#L34)
- [`ANNS.ChapterIII.Hypersurface.chart_invariants`](../ANNS/ChapterIII/ChartInertia.lean#L43)
- [`ANNS.ChapterIII.Hypersurface.leviFlat_preimage`](../ANNS/ChapterIII/ChartInertia.lean#L58)
- [`ANNS.ChapterIII.Hypersurface.leviFlat_iff`](../ANNS/ChapterIII/ChartInertia.lean#L65)

</details>

## III.1.P363 · Locally uniform limits, identity and maximum principles, Liouville and Montel

[局所一様極限・一致の定理・最大値原理・Liouville・Montel · p. 363](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=381)

コンパクト集合ごとに一様有界な正則関数列に対し、同一部分列で全ての多重指数の局所一様収束を得る。局所最大の仮定は近傍での最大。

<details>
<summary>7 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Holomorphic.montel_sequence`](../ANNS/ChapterIII/MontelSequence.lean#L47)
- [`ANNS.ChapterIII.Polydisc.weierstrass`](../ANNS/ChapterIII/PolydiscLimits.lean#L53)
- [`ANNS.ChapterIII.Polydisc.mixed_limit`](../ANNS/ChapterIII/PolydiscLimits.lean#L44)
- [`ANNS.ChapterIII.Polydisc.compose`](../ANNS/ChapterIII/HolomorphicPrinciples.lean#L30)
- [`ANNS.ChapterIII.Polydisc.identity`](../ANNS/ChapterIII/HolomorphicPrinciples.lean#L34)
- [`ANNS.ChapterIII.Polydisc.maximum`](../ANNS/ChapterIII/HolomorphicPrinciples.lean#L43)
- [`ANNS.ChapterIII.Polydisc.liouville`](../ANNS/ChapterIII/HolomorphicPrinciples.lean#L50)

</details>

## III.1.P365 · The Fréchet algebra of holomorphic functions and the kernel of ∂̄

[正則関数の Fréchet 代数と ∂̄ の核 · p. 365](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=383)

コンパクト収束、可算個の上限半ノルム、完備性、閉有界集合のコンパクト性。滑らかな (0,1) 形式は標準基底での係数の組。∂̄ の核と構造層の関数環を結び、位相の一致を証明。

<details>
<summary>26 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Holomorphic.kerDbarEquiv`](../ANNS/ChapterIII/DbarKernel.lean#L80)
- [`ANNS.ChapterIII.Holomorphic.ker_dbar`](../ANNS/ChapterIII/DbarKernel.lean#L75)
- [`ANNS.ChapterIII.Holomorphic.kernel_iff`](../ANNS/ChapterIII/DbarKernel.lean#L57)
- [`ANNS.ChapterIII.Holomorphic.dbar`](../ANNS/ChapterIII/SmoothDbar.lean#L66)
- [`ANNS.ChapterIII.Holomorphic.dbar_apply`](../ANNS/ChapterIII/SmoothDbar.lean#L70)
- [`ANNS.ChapterIII.Holomorphic.realPartial`](../ANNS/ChapterIII/SmoothDbar.lean#L57)
- [`ANNS.ChapterIII.Holomorphic.AlgebraOn`](../ANNS/ChapterIII/HolomorphicAlgebra.lean#L51)
- [`ANNS.ChapterIII.Holomorphic.toHol`](../ANNS/ChapterIII/HolomorphicAlgebra.lean#L53)
- [`ANNS.ChapterIII.Holomorphic.empty_algebra`](../ANNS/ChapterIII/HolomorphicAlgebra.lean#L70)
- [`ANNS.ChapterIII.Holomorphic.compactAlgebra_closed`](../ANNS/ChapterIII/HolomorphicClosed.lean#L34)
- [`ANNS.ChapterIII.Holomorphic.compactAlgebra_complete`](../ANNS/ChapterIII/HolomorphicClosed.lean#L41)
- [`ANNS.ChapterIII.Holomorphic.compactAlgebra_metrizable`](../ANNS/ChapterIII/HolomorphicClosed.lean#L44)
- [`ANNS.ChapterIII.Holomorphic.tendsto_iff`](../ANNS/ChapterIII/HolomorphicClosed.lean#L47)
- [`ANNS.ChapterIII.Holomorphic.forget_continuous`](../ANNS/ChapterIII/SmoothRestriction.lean#L55)
- [`ANNS.ChapterIII.Holomorphic.kernel_closed`](../ANNS/ChapterIII/SmoothRestriction.lean#L77)
- [`ANNS.ChapterIII.Holomorphic.kernelEquiv`](../ANNS/ChapterIII/KernelEquivalence.lean#L80)
- [`ANNS.ChapterIII.Holomorphic.restrictKernel_open`](../ANNS/ChapterIII/KernelEquivalence.lean#L52)
- [`ANNS.ChapterIII.CompactOpen.compact_seminorms`](../ANNS/ChapterIII/CompactSuprema.lean#L75)
- [`ANNS.ChapterIII.CompactOpen.supNorm`](../ANNS/ChapterIII/CompactSuprema.lean#L59)
- [`ANNS.ChapterIII.CompactOpen.supNorm_le_iff`](../ANNS/ChapterIII/CompactSuprema.lean#L65)
- [`ANNS.ChapterIII.CompactOpen.vonN_iff`](../ANNS/ChapterIII/CompactBounds.lean#L28)
- [`ANNS.ChapterIII.Holomorphic.frechet`](../ANNS/ChapterIII/MontelSequence.lean#L36)
- [`ANNS.ChapterIII.Holomorphic.bounded_iff`](../ANNS/ChapterIII/MontelSequence.lean#L30)
- [`ANNS.ChapterIII.Holomorphic.montel`](../ANNS/ChapterIII/HolomorphicMontel.lean#L37)
- [`ANNS.ChapterIII.Holomorphic.montel_bounded`](../ANNS/ChapterIII/HolomorphicMontel.lean#L47)
- [`ANNS.ChapterIII.Holomorphic.subsequence`](../ANNS/ChapterIII/HolomorphicMontel.lean#L53)

</details>

## III.1.P369 · Holomorphic inverse and implicit function theorems

[正則逆関数定理・正則陰関数定理 · p. 369](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=387)

正則な逆写像を実際の開近傍で構成。陰関数は直積開近傍の零点集合全体を表し、その領域内で一意。どちらも零次元に対応。

<details>
<summary>10 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Biholomorphic.inverse_theorem`](../ANNS/ChapterIII/HolomorphicInverse.lean#L33)
- [`ANNS.ChapterIII.Biholomorphic.det_bijective`](../ANNS/ChapterIII/HolomorphicInverse.lean#L26)
- [`ANNS.ChapterIII.Implicit.implicit_theorem`](../ANNS/ChapterIII/HolomorphicImplicit.lean#L77)
- [`ANNS.ChapterIII.Implicit.Graph`](../ANNS/ChapterIII/HolomorphicImplicit.lean#L26)
- [`ANNS.ChapterIII.Implicit.Graph.unique`](../ANNS/ChapterIII/HolomorphicImplicit.lean#L38)
- [`ANNS.ChapterIII.Biholomorphic.shrink`](../ANNS/ChapterIII/BiholomorphicGerm.lean#L24)
- [`ANNS.ChapterIII.Biholomorphic.local_inverse`](../ANNS/ChapterIII/BiholomorphicGerm.lean#L44)
- [`ANNS.ChapterIII.Implicit.block`](../ANNS/ChapterIII/ImplicitBlock.lean#L25)
- [`ANNS.ChapterIII.Implicit.block_bijective`](../ANNS/ChapterIII/ImplicitBlock.lean#L40)
- [`ANNS.ChapterIII.Implicit.block_inverse`](../ANNS/ChapterIII/ImplicitBlock.lean#L54)

</details>

## III.1.P371 · Biholomorphisms, dimension, function algebras and vector fields

[双正則写像・次元・関数環・ベクトル場 · p. 371](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=389)

非空開集合の次元の一致は接空間の線形同型から証明。逆行列、正則関数の Fréchet 代数の同型、正則ベクトル場の押し出しとその逆を含む。

<details>
<summary>18 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Biholomorphic`](../ANNS/ChapterIII/Biholomorphic.lean#L24)
- [`ANNS.ChapterIII.Biholomorphic.homeo`](../ANNS/ChapterIII/Biholomorphic.lean#L39)
- [`ANNS.ChapterIII.Biholomorphic.bijOn`](../ANNS/ChapterIII/Biholomorphic.lean#L53)
- [`ANNS.ChapterIII.Biholomorphic.symm`](../ANNS/ChapterIII/Biholomorphic.lean#L36)
- [`ANNS.ChapterIII.Biholomorphic.trans`](../ANNS/ChapterIII/Biholomorphic.lean#L60)
- [`ANNS.ChapterIII.Biholomorphic.analytic_comp_iff`](../ANNS/ChapterIII/Biholomorphic.lean#L70)
- [`ANNS.ChapterIII.Biholomorphic.differential`](../ANNS/ChapterIII/BiholomorphicDifferential.lean#L36)
- [`ANNS.ChapterIII.Biholomorphic.dimension`](../ANNS/ChapterIII/BiholomorphicDifferential.lean#L49)
- [`ANNS.ChapterIII.Biholomorphic.jacobian_product`](../ANNS/ChapterIII/BiholomorphicDifferential.lean#L53)
- [`ANNS.ChapterIII.Biholomorphic.inverse_matrix`](../ANNS/ChapterIII/BiholomorphicDifferential.lean#L62)
- [`ANNS.ChapterIII.Biholomorphic.det_ne`](../ANNS/ChapterIII/BiholomorphicDifferential.lean#L65)
- [`ANNS.ChapterIII.Biholomorphic.pullEquiv`](../ANNS/ChapterIII/BiholomorphicPull.lean#L56)
- [`ANNS.ChapterIII.Biholomorphic.pullEquiv_value`](../ANNS/ChapterIII/BiholomorphicPull.lean#L67)
- [`ANNS.ChapterIII.Biholomorphic.analytic_map`](../ANNS/ChapterIII/HolomorphicVector.lean#L26)
- [`ANNS.ChapterIII.Biholomorphic.of_differentiable`](../ANNS/ChapterIII/HolomorphicVector.lean#L32)
- [`ANNS.ChapterIII.Biholomorphic.pushed_apply`](../ANNS/ChapterIII/HolomorphicVector.lean#L40)
- [`ANNS.ChapterIII.Biholomorphic.pushed_analytic`](../ANNS/ChapterIII/HolomorphicVector.lean#L43)
- [`ANNS.ChapterIII.Biholomorphic.pushed_inverse`](../ANNS/ChapterIII/HolomorphicVector.lean#L52)

</details>

## III.1.P373 · Pullback of currents and invariance of semipositivity

[カレントの引き戻しと半正値性の不変性 · p. 373](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=391)

逆写像でテスト形式を引き戻す原文の式。テスト関数の強双対を係数とする全カレントを扱い、可変試験行列と開集合内で局所有限な正測度による III.1.5 の条件に戻して両方向を証明。

<details>
<summary>41 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Bidegree.pullCurrent_action`](../ANNS/ChapterIII/CurrentPull.lean#L59)
- [`ANNS.ChapterIII.Bidegree.pullCurrent`](../ANNS/ChapterIII/CurrentPull.lean#L46)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_pure`](../ANNS/ChapterIII/CurrentPull.lean#L63)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_cancel`](../ANNS/ChapterIII/CurrentPull.lean#L69)
- [`ANNS.ChapterIII.Bidegree.currentEquiv`](../ANNS/ChapterIII/CurrentPull.lean#L75)
- [`ANNS.ChapterIII.Bidegree.component_current`](../ANNS/ChapterIII/CurrentPull.lean#L79)
- [`ANNS.ChapterIII.Bidegree.Transport.raw_support`](../ANNS/ChapterIII/WeightedSubstitution.lean#L46)
- [`ANNS.ChapterIII.Bidegree.Transport.testLM_continuous`](../ANNS/ChapterIII/WeightedSubstitution.lean#L100)
- [`ANNS.ChapterIII.Bidegree.Transport.testCLM`](../ANNS/ChapterIII/WeightedSubstitution.lean#L116)
- [`ANNS.ChapterIII.Bidegree.action`](../ANNS/ChapterIII/CurrentAction.lean#L74)
- [`ANNS.ChapterIII.Bidegree.action_pure`](../ANNS/ChapterIII/CurrentAction.lean#L77)
- [`ANNS.ChapterIII.Bidegree.action_basic`](../ANNS/ChapterIII/CurrentAction.lean#L80)
- [`ANNS.ChapterIII.Bidegree.action_ext`](../ANNS/ChapterIII/CurrentAction.lean#L104)
- [`ANNS.ChapterIII.Bidegree.complementary`](../ANNS/ChapterIII/ComplementPairing.lean#L71)
- [`ANNS.ChapterIII.Bidegree.read_density`](../ANNS/ChapterIII/ComplementPairing.lean#L82)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_type`](../ANNS/ChapterIII/CurrentPullType.lean#L70)
- [`ANNS.ChapterIII.Bidegree.action_bar`](../ANNS/ChapterIII/CurrentReality.lean#L55)
- [`ANNS.ChapterIII.Bidegree.pullTest_bar`](../ANNS/ChapterIII/CurrentReality.lean#L50)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_bar`](../ANNS/ChapterIII/CurrentReality.lean#L69)
- [`ANNS.ChapterIII.Bidegree.pullCurrent_real`](../ANNS/ChapterIII/CurrentReality.lean#L75)
- [`ANNS.ChapterIII.Bidegree.back_volume`](../ANNS/ChapterIII/TopInvariance.lean#L40)
- [`ANNS.ChapterIII.Bidegree.pointwise_invariants`](../ANNS/ChapterIII/TopInvariance.lean#L78)
- [`ANNS.ChapterIII.Bidegree.rowTest_type`](../ANNS/ChapterIII/PositiveTestForms.lean#L67)
- [`ANNS.ChapterIII.Bidegree.rowTest_pull`](../ANNS/ChapterIII/PositiveTestForms.lean#L89)
- [`ANNS.ChapterIII.Bidegree.finite_chart_image`](../ANNS/ChapterIII/PositivePushforward.lean#L46)
- [`ANNS.ChapterIII.Bidegree.IsPositiveMeasure.transport`](../ANNS/ChapterIII/PositivePushforward.lean#L66)
- [`ANNS.ChapterIII.Bidegree.matrixCurrent`](../ANNS/ChapterIII/PositiveCurrentCoordinates.lean#L58)
- [`ANNS.ChapterIII.Bidegree.action_rows`](../ANNS/ChapterIII/PositiveCurrentCoordinates.lean#L75)
- [`ANNS.ChapterIII.Bidegree.nonnegative_iff`](../ANNS/ChapterIII/PositiveCurrentCoordinates.lean#L85)
- [`ANNS.ChapterIII.Bidegree.coefficients`](../ANNS/ChapterIII/MatrixCurrentEquiv.lean#L41)
- [`ANNS.ChapterIII.Bidegree.matrixCurrent_recover`](../ANNS/ChapterIII/MatrixCurrentEquiv.lean#L44)
- [`ANNS.ChapterIII.Bidegree.recover_matrixCurrent`](../ANNS/ChapterIII/MatrixCurrentEquiv.lean#L67)
- [`ANNS.ChapterIII.Bidegree.matrixCurrent_real`](../ANNS/ChapterIII/MatrixCurrentEquiv.lean#L77)
- [`ANNS.ChapterIII.Bidegree.semipositive_current_iff`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L74)
- [`ANNS.ChapterIII.Bidegree.pullCoeffs`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L51)
- [`ANNS.ChapterIII.Bidegree.pullCoeffs_eq`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L54)
- [`ANNS.ChapterIII.Bidegree.pullCoeffs_cancel`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L58)
- [`ANNS.ChapterIII.Bidegree.pullCoeffs_semipositive`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L68)
- [`ANNS.ChapterIII.Bidegree.pullCoeffs_real`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L64)
- [`ANNS.ChapterIII.Bidegree.nonnegativeTests_iff`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L46)
- [`ANNS.ChapterIII.Bidegree.form_positivity_iff`](../ANNS/ChapterIII/PositiveCurrentPull.lean#L80)

</details>
