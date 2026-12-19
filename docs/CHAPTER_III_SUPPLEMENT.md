# Chapter III · Formulas and text passages

[Chapter III](CHAPTER_III.md) · [第III章](CHAPTER_III.ja.md) · [Numbered entries](CHAPTER_III_LOOKUP.en.md)

Parentheses refer to printed formulas. P denotes the first printed page of a passage.
These 71 references supplement the 177 numbered entries in Chapter III. Choose a page to read the notes or expand a list to open a declaration.

丸括弧は式番号、P は本文の開始ページです。第III章の番号付き177項目を補う71か所の該当ページと宣言を示します。

```sh
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 2
python3 scripts/lookup.py III.1.P369 --lean --all
python3 scripts/lookup.py 'III.2.(145)' --lean --limit 2
```

## III.1.(120) · Cauchy integral formula and estimates for multi-indices

[多重指数の Cauchy 積分公式と評価 · p. 363](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=381)

For a function holomorphic near a closed polydisc the iterated circle integral gives partial derivatives at interior points. The estimates at the center retain the factorials and individual radii. The results include order zero, dimension zero and commutation of derivatives.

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

For a composition of real differentiable maps in several variables, the Wirtinger derivative in the holomorphic direction is a sum of two terms. The comparison includes real tangent vectors and preservation of type for holomorphic maps.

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

Under real differentiability the chain rule also accounts for the antiholomorphic derivatives of the conjugate components.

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

The smooth local flow satisfies the initial condition and the componentwise evolution equation. Interchanging time and initial-value derivatives and using uniqueness for the variational equation establishes holomorphy at each time. Negative time gives the local inverse.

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

For a holomorphic map the real Jacobian determinant equals the squared absolute value of the complex Jacobian determinant. Local biholomorphisms preserve orientation.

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

The results apply to smooth forms under holomorphic maps between arbitrary dimensions, to test forms under biholomorphisms, and to currents under biholomorphisms of equal ambient dimension. Mixed degrees are allowed.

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

The matrix convention linear in the first argument agrees with the exterior algebra and real alternating forms. Changes by general invertible matrices preserve rank and the counts of positive, negative and zero eigenvalues.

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

The composition uses a holomorphic map between arbitrary dimensions and a complex-valued C² function. For a biholomorphic map and a real-valued function the results compare rank, inertia, positivity, semipositivity and vanishing.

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

An invertible matrix compares the orthonormal tangent frames on the two sides. The rank is independent of the defining function. The inertia indices are preserved for consistent choices of side. Levi flatness is compared along the entire set.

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

## III.1.(129) · Existence and converse for Kähler normal coordinates

[正則な Kähler 正規座標の存在と逆 · p. 376](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=394)

Holomorphic coordinates making the metric matrix the identity with vanishing first derivatives at the point exist precisely when the fundamental form is closed at that point.

計量行列を単位行列にし一次の項を消す正則座標が存在することと、その点での閉性の同値。

<details>
<summary>1 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.NormalCoordinates.remark_1_25`](../ANNS/ChapterIII/HolomorphicCoordinates.lean#L50)

</details>

## III.1.(130) · Uniform bounds for point evaluations on a smaller ball

[縮小した球の上での評価の一様有界性 · p. 377](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=395)

The squared norm of point evaluation is controlled by the integral on the sphere. The same constant applies to functions in the completion.

球面の二乗積分と点評価のノルムを比較する。完備化後の関数にも同じ定数を適用。

<details>
<summary>5 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Hardy.formula_130`](../ANNS/ChapterIII/HardyAnalyticBound.lean#L79)
- [`ANNS.ChapterIII.Hardy.formula_130_sq`](../ANNS/ChapterIII/HardyAnalyticBound.lean#L65)
- [`ANNS.ChapterIII.Hardy.evalBoundSq_eq`](../ANNS/ChapterIII/HardyEvaluationBound.lean#L36)
- [`ANNS.ChapterIII.Hardy.function_bound`](../ANNS/ChapterIII/HardyFunction.lean#L39)
- [`ANNS.ChapterIII.Hardy.function_uniform`](../ANNS/ChapterIII/HardyFunction.lean#L44)

</details>

## III.1.(131) · Quotient and remainder in Weierstrass division

[Weierstraß 除法の余りと商 · p. 379](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=397)

Division of a holomorphic germ gives a unique holomorphic quotient and a unique remainder of degree below the specified order.

正則関数の芽を、正則な商と指定次数未満の一意な余りに分解する。

<details>
<summary>2 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Weierstrass.theorem_1_28`](../ANNS/ChapterIII/WeierstrassDivision.lean#L80)
- [`ANNS.ChapterIII.Weierstrass.division_unique`](../ANNS/ChapterIII/WeierstrassDivision.lean#L50)

</details>

## III.1.(132) · Weierstrass preparation

[Weierstraß 準備定理の分解 · p. 380](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=398)

The factorization into a unit and a Weierstrass polynomial of the prescribed degree is unique.

単元と指定次数の Weierstraß 多項式の積としての一意分解。

<details>
<summary>2 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Weierstrass.theorem_1_29`](../ANNS/ChapterIII/Preparation.lean#L72)
- [`ANNS.ChapterIII.Weierstrass.preparation_unique`](../ANNS/ChapterIII/Preparation.lean#L62)

</details>

## III.1.(133) · Quotients of polynomial rings and of rings of holomorphic germs

[多項式の商環と正則関数の芽の商環 · p. 382](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=400)

The algebra isomorphism over the coefficient ring is computed on residue classes.

係数環上の代数同型と剰余類での値。

<details>
<summary>2 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Weierstrass.proposition_1_31_algebra`](../ANNS/ChapterIII/WeierstrassQuotient.lean#L84)
- [`ANNS.ChapterIII.Weierstrass.proposition_1_31_algebra_mk`](../ANNS/ChapterIII/WeierstrassQuotient.lean#L87)

</details>

## III.1.(134) · A free basis for the quotient by a Weierstrass polynomial

[Weierstraß 多項式による商の自由基底 · p. 382](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=400)

The coefficients of the remainder give a module isomorphism and a basis of consecutive powers.

余りの係数による加群同型と冪基底。

<details>
<summary>4 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Weierstrass.proposition_1_31_module`](../ANNS/ChapterIII/WeierstrassBasis.lean#L48)
- [`ANNS.ChapterIII.Weierstrass.proposition_1_31_module_apply`](../ANNS/ChapterIII/WeierstrassBasis.lean#L52)
- [`ANNS.ChapterIII.Weierstrass.proposition_1_31_module_symm`](../ANNS/ChapterIII/WeierstrassBasis.lean#L59)
- [`ANNS.ChapterIII.Weierstrass.powerBasis`](../ANNS/ChapterIII/WeierstrassBasis.lean#L66)

</details>

## III.1.(135) · Generation of a relation sheaf at all stalks of one neighborhood

[同じ近傍のすべての茎での関係層の生成 · p. 385](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=403)

Generation at every stalk is equivalent to an epimorphism of sheaves of modules. The lifting property for sections is local.

各茎での生成を加群層のエピ射と同定する。切断の持ち上げは局所的。

<details>
<summary>3 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.remark_1_37`](../ANNS/ChapterIII/GenerationEpi.lean#L93)
- [`ANNS.ChapterIII.Coherence.spans_iff_epi`](../ANNS/ChapterIII/GenerationEpi.lean#L65)
- [`ANNS.ChapterIII.Coherence.spans_iff_local_lifts`](../ANNS/ChapterIII/GenerationEpi.lean#L79)

</details>

## III.1.P363 · Locally uniform limits, identity and maximum principles, Liouville and Montel

[局所一様極限・一致の定理・最大値原理・Liouville・Montel · p. 363](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=381)

For a sequence of holomorphic functions uniformly bounded on each compact subset, one subsequence gives locally uniform convergence of the derivatives for every multi-index. A local maximum means a maximum on a neighborhood.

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

The compact-open topology is described by countably many supremum seminorms. The space is complete and every closed bounded subset is compact. Expressing smooth (0,1)-forms by their coefficients identifies the kernel of ∂̄ with the ring of sections of the structure sheaf, including agreement of the topologies.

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

The holomorphic inverse is defined on open neighborhoods. In a product neighborhood the implicit function describes the entire zero set and is unique there. Both constructions allow dimension zero.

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

An isomorphism of tangent spaces gives equality of dimensions for biholomorphic nonempty open sets. The results include the inverse matrix, the induced isomorphism of Fréchet algebras of holomorphic functions, and pushforward of holomorphic vector fields with its inverse.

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

Pulling back test forms by the inverse map defines the pullback of currents with coefficients in the strong dual of test functions. Both directions of the semipositivity criterion use the variable test matrices and locally finite positive measures of III.1.5.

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

## III.2.(138) · Local models and holomorphic charts

[局所模型と正則チャート · p. 396](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=414)

Charts give isomorphisms of locally ringed spaces. Conversely, the isomorphisms give biholomorphic chart transitions. The identification of sections of the local model with Oka sections commutes with restriction.

チャートが局所環付き空間の同型を与えることと、同型からの双正則遷移の導出。局所模型の切断と固定版 Oka の切断の同型は制限と可換。

<details>
<summary>26 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.Atlas.ChartModel.chart_iso`](../ANNS/ChapterIII/ChartEmbedding.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.ChartModel.param_open`](../ANNS/ChapterIII/ChartEmbedding.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.ChartModel.param_regular`](../ANNS/ChapterIII/ChartEmbedding.lean#L39)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.modelIso`](../ANNS/ChapterIII/DomainComparison.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.domainSections`](../ANNS/ChapterIII/DomainComparison.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.domainSections_apply`](../ANNS/ChapterIII/DomainComparison.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.domainSections_restrict`](../ANNS/ChapterIII/DomainComparison.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.domain`](../ANNS/ChapterIII/LocalComplexModel.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.plain`](../ANNS/ChapterIII/LocalComplexModel.lean#L29)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.domain_iff`](../ANNS/ChapterIII/LocalComplexModel.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.domain_map_iff`](../ANNS/ChapterIII/LocalComplexModel.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.Patch.toChart`](../ANNS/ChapterIII/ComplexPatch.lean#L32)
- [`ANNS.ChapterIII.ComplexGeometry.Patch.source`](../ANNS/ChapterIII/ComplexPatch.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Patch.target`](../ANNS/ChapterIII/ComplexPatch.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.Patch.modeledAt`](../ANNS/ChapterIII/ComplexPatch.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.Patch.chart_i`](../ANNS/ChapterIII/ComplexPatch.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.Patch.symm_chart`](../ANNS/ChapterIII/ComplexPatch.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.Patch.transition`](../ANNS/ChapterIII/PatchTransition.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.induced`](../ANNS/ChapterIII/PatchTransition.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.induced_admits`](../ANNS/ChapterIII/PatchTransition.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.induced_equivalent`](../ANNS/ChapterIII/PatchTransition.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.Reconstruction.represents_iff`](../ANNS/ChapterIII/PatchDescent.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.Reconstruction.asFunction_bijective`](../ANNS/ChapterIII/PatchDescent.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.change_id`](../ANNS/ChapterIII/ChartOverlap.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.change`](../ANNS/ChapterIII/ChartOverlap.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.coord_analytic`](../ANNS/ChapterIII/ChartOverlap.lean#L49)

</details>

## III.2.(139) · Complexification of the real tangent space and the holomorphic tangent bundle

[実接空間の複素化と正則接束 · p. 399](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=417)

On ℂ ⊗[ℝ] TₓX the two eigenspaces give a direct sum with the expected ranks, natural under differentials of holomorphic maps. The tangent bundle has holomorphic transitions and projection, with a criterion for holomorphic vector fields in terms of coefficients.

実接空間の ℂ ⊗[ℝ] TₓX 上で固有空間の直和、各階数、正則写像の微分との自然性を証明。接束全体では正則な遷移、射影、ベクトル場の係数判定も含む。

<details>
<summary>33 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.formula_139`](../ANNS/ChapterIII/RealComplexStructure.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.complexStructure`](../ANNS/ChapterIII/RealComplexStructure.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.J_square`](../ANNS/ChapterIII/RealComplexStructure.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.J_coordinates`](../ANNS/ChapterIII/RealComplexStructure.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.smooth_J`](../ANNS/ChapterIII/SmoothComplexStructure.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.frame`](../ANNS/ChapterIII/TangentEigenspaces.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.intertwines`](../ANNS/ChapterIII/TangentEigenspaces.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.splitting`](../ANNS/ChapterIII/TangentEigenspaces.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.rank`](../ANNS/ChapterIII/TangentEigenspaces.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.identification`](../ANNS/ChapterIII/TangentIdentification.lean#L25)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.remark_1_1`](../ANNS/ChapterIII/TangentIdentification.lean#L34)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.real_intersection`](../ANNS/ChapterIII/TangentIdentification.lean#L39)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.partialZ_coordinates`](../ANNS/ChapterIII/TangentIdentification.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.Complexification.natural`](../ANNS/ChapterIII/TangentIdentification.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.derivative`](../ANNS/ChapterIII/NativeComplexDerivative.lean#L38)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.mfderiv_complex`](../ANNS/ChapterIII/NativeComplexDerivative.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.mfderiv_real`](../ANNS/ChapterIII/NativeComplexDerivative.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.tangent10`](../ANNS/ChapterIII/NativeComplexDerivative.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.tangent10_natural`](../ANNS/ChapterIII/NativeComplexDerivative.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.velocity`](../ANNS/ChapterIII/VelocityCharts.lean#L36)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.velocity_good`](../ANNS/ChapterIII/VelocityCharts.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.velocity_matrix`](../ANNS/ChapterIII/VelocityCharts.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.total`](../ANNS/ChapterIII/TangentTrivializations.lean#L32)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.frame`](../ANNS/ChapterIII/TangentTrivializations.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.change`](../ANNS/ChapterIII/TangentTrivializations.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.compatible`](../ANNS/ChapterIII/TangentTrivializations.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.atlas`](../ANNS/ChapterIII/HolomorphicTangent.lean#L31)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.manifold`](../ANNS/ChapterIII/HolomorphicTangent.lean#L34)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.dimension`](../ANNS/ChapterIII/HolomorphicTangent.lean#L38)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.projection`](../ANNS/ChapterIII/HolomorphicTangent.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.forward`](../ANNS/ChapterIII/HolomorphicTangent.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.backward`](../ANNS/ChapterIII/HolomorphicTangent.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.vector_field_iff`](../ANNS/ChapterIII/HolomorphicTangent.lean#L57)

</details>

## III.2.(140) · The fundamental form on tangent vectors and the volume formula

[基本形式の成分と接ベクトル上の評価、体積公式 · p. 401](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=419)

The comparison records the factor 1/2 in the identification of the Wirtinger basis with (139). The metric and g(u,v) = ω(u,Jv) are recovered on the mathlib tangent space. The formula ωⁿ/n! for volume holds without assuming closedness.

Wirtinger の基底と (139) への同一視の係数 1/2 を区別。計量の復元と g(u,v) = ω(u,Jv) は mathlib の接空間上で証明。ωⁿ/n! の公式は閉性を仮定しない。

<details>
<summary>12 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.formula_140`](../ANNS/ChapterIII/MetricEvaluation.lean#L36)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.change`](../ANNS/ChapterIII/MetricEvaluation.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.volume`](../ANNS/ChapterIII/MetricEvaluation.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.volume_in_frame`](../ANNS/ChapterIII/MetricEvaluation.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.pair`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.PositiveForm.complexPair`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.barT`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.wirtinger`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.recover`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.realPair`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L80)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.PositiveForm.evaluate`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L87)
- [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.realPair_eq`](../ANNS/ChapterIII/IntrinsicHermitian.lean#L94)

</details>

## III.2.(141) · Coordinate subspaces and the induced atlas

[座標部分空間と誘導アトラス · p. 401](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=419)

The subspace retains the first m coordinates and sets the remaining r to zero, including m = 0 and r = 0. Coordinate formulas for the inclusion give holomorphic transitions between charts.

先頭 m 個の座標を残し、残り r 個を零にする。m = 0 または r = 0 も含む。包含写像の座標表示とチャート間の正則な遷移を検証。

<details>
<summary>16 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.formula_141`](../ANNS/ChapterIII/AdaptedSlice.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame`](../ANNS/ChapterIII/AdaptedSlice.lean#L30)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.dimension`](../ANNS/ChapterIII/AdaptedSlice.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.param`](../ANNS/ChapterIII/AdaptedSlice.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.blocks`](../ANNS/ChapterIII/SliceCoordinates.lean#L29)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.first`](../ANNS/ChapterIII/SliceCoordinates.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.last`](../ANNS/ChapterIII/SliceCoordinates.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.incl`](../ANNS/ChapterIII/SliceCoordinates.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.incl_first`](../ANNS/ChapterIII/SliceCoordinates.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.injective`](../ANNS/ChapterIII/SliceCoordinates.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.surjective`](../ANNS/ChapterIII/SliceCoordinates.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.chart`](../ANNS/ChapterIII/SliceChart.lean#L33)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.center`](../ANNS/ChapterIII/SliceChart.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.coord_inclusion`](../ANNS/ChapterIII/SliceChart.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.inclusion`](../ANNS/ChapterIII/SliceChart.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.transition`](../ANNS/ChapterIII/SliceChart.lean#L73)

</details>

## III.2.(142) · Changes of local trivialization and holomorphic matrices

[局所自明化の変換と正則行列 · p. 403](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=421)

Entrywise holomorphy, holomorphy of the action on the product and the invertible matrix condition in II.3.103 are compared. Evaluating the transition matrix from the sheaf of sections recovers the original change of fiber coordinates.

各成分の正則性、積上の作用の正則性、II.3.103 の可逆行列条件を比較。切断の層から得た遷移行列の点での値が元のファイバー変換に等しい。

<details>
<summary>5 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.formula_142`](../ANNS/ChapterIII/BundleTransition.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.transitions_iff`](../ANNS/ChapterIII/BundleTransition.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.matrix_iff`](../ANNS/ChapterIII/BundleMatrix.lean#L42)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.transition_apply`](../ANNS/ChapterIII/BundleActualAtlas.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.regular_cocycle`](../ANNS/ChapterIII/BundleActualAtlas.lean#L84)

</details>

## III.2.(143) · The fiber as a quotient of the stalk of sections

[切断の茎の剰余とファイバーの自然同型 · p. 404](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=422)

The kernel of evaluation is the product of the maximal ideal with the stalk. The induced complex linear isomorphism is natural for sheaf morphisms and linear maps of fibers.

評価の核は極大イデアル倍。剰余からファイバーへの複素線形同型を与え、任意の層の射とファイバーの線形写像の双方で自然性を証明。

<details>
<summary>6 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_143`](../ANNS/ChapterIII/BundleFiber.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_143_germ`](../ANNS/ChapterIII/BundleFiber.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.residueZero`](../ANNS/ChapterIII/BundleFiber.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.vanish_iff`](../ANNS/ChapterIII/BundleFiber.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_143_map`](../ANNS/ChapterIII/BundleFiber.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_143_linear`](../ANNS/ChapterIII/BundleFiber.lean#L76)

</details>

## III.2.(144) · Local coordinates on the blow-up and the blow-down map

[ブローアップの局所座標とブローダウン · p. 407](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=425)

In the chart with pivot i the map has coordinates vⁱ = t and vʲ = tuʲ for j ≠ i. The results give holomorphic chart inverses and identify t = 0 with the zero section.

任意のピボット i で vⁱ=t, vʲ=tuʲ。座標の逆写像と正則性を構成し、t=0 が零切断となることを証明。

<details>
<summary>24 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.Tautological.formula_144`](../ANNS/ChapterIII/BlowdownParameters.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.param`](../ANNS/ChapterIII/BlowdownParameters.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.param_line`](../ANNS/ChapterIII/BlowdownParameters.lean#L39)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.param_beta`](../ANNS/ChapterIII/BlowdownParameters.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.param_lead`](../ANNS/ChapterIII/BlowdownParameters.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.param_rest`](../ANNS/ChapterIII/BlowdownParameters.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.param_regular`](../ANNS/ChapterIII/BlowdownParameters.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.recover`](../ANNS/ChapterIII/BlowdownParameters.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.admitted`](../ANNS/ChapterIII/BlowdownChart.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.readChart`](../ANNS/ChapterIII/BlowdownChart.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.writeChart`](../ANNS/ChapterIII/BlowdownChart.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.blocks_read`](../ANNS/ChapterIII/BlowdownChart.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.good_read`](../ANNS/ChapterIII/BlowdownChart.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.regular_write`](../ANNS/ChapterIII/BlowdownChart.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.coord`](../ANNS/ChapterIII/BlowdownChart.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.pure`](../ANNS/ChapterIII/BlowdownChart.lean#L86)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.normal_coordinate`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.centerFiber`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L35)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.normal_zero`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.slice`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.centered`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.hypersurface`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.dimension`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.Tautological.exceptionalIso`](../ANNS/ChapterIII/ExceptionalHypersurface.lean#L75)

</details>

## III.2.(145) · The Dolbeault operator in a holomorphic frame and restriction

[正則局所枠での ∂̄ の成分表示と制限 · p. 409](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=427)

For a holomorphic vector bundle on an open set, coefficients indexed by increasing multi-indices and compatible under chart and frame changes determine smooth forms. The results include gluing, restriction of ∂̄ and its local formula.

任意の開集合の上で実際の正則ベクトル束を指定し、増加多重指数による係数表示と座標・枠の一致条件から滑らかな形式を構成。層の貼り合わせと ∂̄ の制限・座標計算を含む。

<details>
<summary>83 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_145`](../ANNS/ChapterIII/BundleDolbeault.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar`](../ANNS/ChapterIII/BundleDolbeault.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar_change`](../ANNS/ChapterIII/BundleDolbeault.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar_restrict`](../ANNS/ChapterIII/BundleDolbeault.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar_square`](../ANNS/ChapterIII/BundleDolbeault.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.mini_exercise_2_17_i`](../ANNS/ChapterIII/BundleDolbeault.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dolbeault_square`](../ANNS/ChapterIII/DolbeaultSheaf.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formPresheaf`](../ANNS/ChapterIII/DolbeaultSheaf.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.form_isSheaf`](../ANNS/ChapterIII/DolbeaultSheaf.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formSheaf`](../ANNS/ChapterIII/DolbeaultSheaf.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dolbeault`](../ANNS/ChapterIII/DolbeaultSheaf.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.dbar_coord`](../ANNS/ChapterIII/ClosedColumns.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.zero_iff`](../ANNS/ChapterIII/ClosedColumns.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.good_point`](../ANNS/ChapterIII/ClosedColumns.lean#L70)
- [`ANNS.ChapterIII.Bidegree.WithFrame.emptyIndex`](../ANNS/ChapterIII/DolbeaultCoefficients.lean#L26)
- [`ANNS.ChapterIII.Bidegree.WithFrame.empty_unique`](../ANNS/ChapterIII/DolbeaultCoefficients.lean#L29)
- [`ANNS.ChapterIII.Bidegree.WithFrame.word_single`](../ANNS/ChapterIII/DolbeaultCoefficients.lean#L31)
- [`ANNS.ChapterIII.Bidegree.WithFrame.prepend_anti`](../ANNS/ChapterIII/DolbeaultCoefficients.lean#L41)
- [`ANNS.ChapterIII.Bidegree.WithFrame.coordinate_formula`](../ANNS/ChapterIII/DolbeaultCoefficients.lean#L46)
- [`ANNS.ChapterIII.Bidegree.WithFrame.coefficient_anti`](../ANNS/ChapterIII/DolbeaultCoefficients.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Inside`](../ANNS/ChapterIII/FormSections.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Columns`](../ANNS/ChapterIII/FormSections.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Matching`](../ANNS/ChapterIII/FormSections.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.ofDegree`](../ANNS/ChapterIII/FormSections.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.smoothForms`](../ANNS/ChapterIII/FormSections.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form`](../ANNS/ChapterIII/FormSections.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.change`](../ANNS/ChapterIII/FormSections.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.degree`](../ANNS/ChapterIII/FormSections.lean#L84)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.ext`](../ANNS/ChapterIII/FormSections.lean#L87)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.restrictForm`](../ANNS/ChapterIII/FormSections.lean#L93)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display`](../ANNS/ChapterIII/FormDisplay.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.display`](../ANNS/ChapterIII/FormDisplay.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.displays_cover`](../ANNS/ChapterIII/FormDisplay.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.dim`](../ANNS/ChapterIII/FormDisplay.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.e`](../ANNS/ChapterIII/FormDisplay.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.domain`](../ANNS/ChapterIII/FormDisplay.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.to_domain`](../ANNS/ChapterIII/FormDisplay.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.from_domain`](../ANNS/ChapterIII/FormDisplay.lean#L80)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.cut`](../ANNS/ChapterIII/FormDisplay.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.cut_le`](../ANNS/ChapterIII/FormDisplay.lean#L88)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.cut_in`](../ANNS/ChapterIII/FormDisplay.lean#L90)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.analytic`](../ANNS/ChapterIII/FormDisplay.lean#L92)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.coords`](../ANNS/ChapterIII/FormEntries.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.substitution`](../ANNS/ChapterIII/FormEntries.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.coefficient`](../ANNS/ChapterIII/FormEntries.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.coefficient_good`](../ANNS/ChapterIII/FormEntries.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.coefficient_formula`](../ANNS/ChapterIII/FormEntries.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.analytic_coeff`](../ANNS/ChapterIII/FormEntries.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.entries`](../ANNS/ChapterIII/FormEntries.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.entries_eq`](../ANNS/ChapterIII/FormEntries.lean#L79)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.hol_entries`](../ANNS/ChapterIII/FormEntries.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transform`](../ANNS/ChapterIII/FormEntries.lean#L86)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transform_anti`](../ANNS/ChapterIII/FormEntries.lean#L90)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.atPoint`](../ANNS/ChapterIII/FormTransition.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.ext`](../ANNS/ChapterIII/FormTransition.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.at_transform`](../ANNS/ChapterIII/FormTransition.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.coords_self`](../ANNS/ChapterIII/FormTransition.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.at_cut`](../ANNS/ChapterIII/FormTransition.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point`](../ANNS/ChapterIII/FormEvaluation.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_eq`](../ANNS/ChapterIII/FormEvaluation.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_cut`](../ANNS/ChapterIII/FormEvaluation.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_restrict`](../ANNS/ChapterIII/FormEvaluation.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_degree`](../ANNS/ChapterIII/FormEvaluation.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_ext`](../ANNS/ChapterIII/FormEvaluation.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_change`](../ANNS/ChapterIII/FormOverlap.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_dbar`](../ANNS/ChapterIII/FormOverlap.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_column`](../ANNS/ChapterIII/FormOverlap.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_zero`](../ANNS/ChapterIII/FormOverlap.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_add`](../ANNS/ChapterIII/FormOverlap.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point_smul`](../ANNS/ChapterIII/FormOverlap.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Values`](../ANNS/ChapterIII/FormAssembly.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SmoothValues`](../ANNS/ChapterIII/FormAssembly.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SmoothValues.cut`](../ANNS/ChapterIII/FormAssembly.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SmoothValues.realize`](../ANNS/ChapterIII/FormAssembly.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SmoothValues.assemble`](../ANNS/ChapterIII/FormAssembly.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.Agrees`](../ANNS/ChapterIII/FormGluing.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.paste`](../ANNS/ChapterIII/FormGluing.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.paste_eq`](../ANNS/ChapterIII/FormGluing.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.paste_smooth`](../ANNS/ChapterIII/FormGluing.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.glue`](../ANNS/ChapterIII/FormGluing.lean#L83)
- [`ANNS.ChapterIII.Bidegree.WithFrame.smooth_coordinate`](../ANNS/ChapterIII/LocalFormSmooth.lean#L23)
- [`ANNS.ChapterIII.Bidegree.WithFrame.realize_local`](../ANNS/ChapterIII/LocalFormSmooth.lean#L33)
- [`ANNS.ChapterIII.Bidegree.WithFrame.evaluate_type`](../ANNS/ChapterIII/LocalFormSmooth.lean#L46)

</details>

## III.2.(146) · The square of a connection and the global endomorphism-valued curvature form

[接続の二乗、曲率の変換則と大域的な自己準同型値 2 形式 · p. 411](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=429)

Locally D²u = (dΓ + Γ∧Γ)∧u. Smooth inverses of transition matrices give the transformation law for the connection and conjugation for curvature, compatibly with restriction. The resulting global End(E)-valued 2-form acts by D².

局所式 D²u = (dΓ + Γ∧Γ)∧u を示し、実際の遷移行列の滑らかな逆、接続行列の変換則、曲率の共役変換と制限との可換性を証明。大域的な End(E) 値 2 形式の作用は D の二乗。

<details>
<summary>34 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.square`](../ANNS/ChapterIII/CurvatureTensor.lean#L93)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.EndForm`](../ANNS/ChapterIII/CurvatureTensor.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.EndForm.restrict`](../ANNS/ChapterIII/CurvatureTensor.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.EndForm.wedge`](../ANNS/ChapterIII/CurvatureTensor.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.EndForm.wedge_degree`](../ANNS/ChapterIII/CurvatureTensor.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.tensor`](../ANNS/ChapterIII/CurvatureTensor.lean#L86)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.tensor_restrict`](../ANNS/ChapterIII/CurvatureTensor.lean#L91)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.formula_146`](../ANNS/ChapterIII/ConnectionExtension.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.D`](../ANNS/ChapterIII/ConnectionExtension.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.D_apply`](../ANNS/ChapterIII/ConnectionExtension.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.restrict_D`](../ANNS/ChapterIII/ConnectionExtension.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.connection`](../ANNS/ChapterIII/ConnectionExtension.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.on_sections`](../ANNS/ChapterIII/ConnectionExtension.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change_curvature`](../ANNS/ChapterIII/ConnectionFrameChange.lean#L93)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transition_mul`](../ANNS/ChapterIII/ConnectionFrameChange.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transition_unit`](../ANNS/ChapterIII/ConnectionFrameChange.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.inverseTransition`](../ANNS/ChapterIII/ConnectionFrameChange.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.left_transition`](../ANNS/ChapterIII/ConnectionFrameChange.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.right_transition`](../ANNS/ChapterIII/ConnectionFrameChange.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change_matrix`](../ANNS/ChapterIII/ConnectionFrameChange.lean#L87)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.curvature`](../ANNS/ChapterIII/LocalConnection.lean#L34)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_146`](../ANNS/ChapterIII/LocalConnection.lean#L36)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.operate`](../ANNS/ChapterIII/LocalConnection.lean#L29)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.operate_apply`](../ANNS/ChapterIII/LocalConnection.lean#L31)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.curvature_apply`](../ANNS/ChapterIII/LocalConnection.lean#L42)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.front`](../ANNS/ChapterIII/LocalConnection.lean#L46)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.curvature_linear`](../ANNS/ChapterIII/LocalConnection.lean#L48)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.graded`](../ANNS/ChapterIII/LocalConnection.lean#L54)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.connection_leibniz`](../ANNS/ChapterIII/LocalConnection.lean#L66)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Gauge.curvature`](../ANNS/ChapterIII/ConnectionGauge.lean#L60)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Gauge`](../ANNS/ChapterIII/ConnectionGauge.lean#L31)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Gauge.explicit`](../ANNS/ChapterIII/ConnectionGauge.lean#L36)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Gauge.operate`](../ANNS/ChapterIII/ConnectionGauge.lean#L41)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.gauge_of_sections`](../ANNS/ChapterIII/ConnectionGauge.lean#L48)

</details>

## III.2.(147) · The Chern connection matrix and ∂ₕ in a holomorphic frame

[正則枠での Chern 接続行列と ∂ₕ · p. 412](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=430)

With the first argument linear, M = Hᵀ is the complex conjugate of H. The matrix is Γₕ = M⁻¹∂M and the operator is ∂ₕu = M⁻¹∂(Mu). The identity Dₕ = ∂ₕ + ∂̄ holds in every bidegree.

第 1 引数を線形とする規約で M = Hᵀ = H の複素共役。Γₕ = M⁻¹∂M と ∂ₕu = M⁻¹∂(Mu)を区別し、Dₕ = ∂ₕ + ∂̄ を任意双次数で示す。

<details>
<summary>28 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_147_matrix`](../ANNS/ChapterIII/ChernHolomorphicDifferential.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_147_D`](../ANNS/ChapterIII/ChernHolomorphicDifferential.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_147`](../ANNS/ChapterIII/ChernHolomorphicDifferential.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.decomposition`](../ANNS/ChapterIII/ChernHolomorphicDifferential.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.change_hol`](../ANNS/ChapterIII/ChernHolomorphicDifferential.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.partialH`](../ANNS/ChapterIII/ChernHolomorphicDifferential.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.partial_restrict`](../ANNS/ChapterIII/ChernHolomorphicDifferential.lean#L64)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern`](../ANNS/ChapterIII/LocalChernMatrix.lean#L30)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_type`](../ANNS/ChapterIII/LocalChernMatrix.lean#L33)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_equation`](../ANNS/ChapterIII/LocalChernMatrix.lean#L36)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_compatible`](../ANNS/ChapterIII/LocalChernMatrix.lean#L40)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_unique`](../ANNS/ChapterIII/LocalChernMatrix.lean#L45)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.holOp`](../ANNS/ChapterIII/LocalChernMatrix.lean#L50)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.holOp_apply`](../ANNS/ChapterIII/LocalChernMatrix.lean#L53)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.operate_decomp`](../ANNS/ChapterIII/LocalChernMatrix.lean#L56)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_147`](../ANNS/ChapterIII/LocalChernMatrix.lean#L61)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.anti_scalar`](../ANNS/ChapterIII/MetricTransform.lean#L29)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.anti_entries`](../ANNS/ChapterIII/MetricTransform.lean#L34)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.anti_adjoint`](../ANNS/ChapterIII/MetricTransform.lean#L38)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.adj_isUnit`](../ANNS/ChapterIII/MetricTransform.lean#L43)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.op_transform`](../ANNS/ChapterIII/MetricTransform.lean#L51)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_gauge`](../ANNS/ChapterIII/ChernGauge.lean#L30)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.holOp_change`](../ANNS/ChapterIII/ChernGauge.lean#L40)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.holOp_degree`](../ANNS/ChapterIII/HolomorphicPart.lean#L30)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.op_unit`](../ANNS/ChapterIII/HolomorphicPart.lean#L36)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.component_basis`](../ANNS/ChapterIII/HolomorphicPart.lean#L41)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.subtract_anti`](../ANNS/ChapterIII/HolomorphicPart.lean#L49)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.prescribed_iff`](../ANNS/ChapterIII/HolomorphicPart.lean#L53)

</details>

## III.2.(148) · Type (1,1) of the Chern curvature and its Hermitian property on real vectors

[Chern 曲率の (1,1) 型と実接ベクトル上の Hermite 性 · p. 412](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=430)

The curvature of Dₕ is Θₕ = ∂̄Γₕ and ∂ₕ² = 0. The adjoint identity gives a Hermitian fiber endomorphism when iΘₕ is evaluated on real vectors. The result is independent of the presentation and descends to the mathlib real tangent space in pure dimension.

Dₕ² の大域的な係数 Θₕ = ∂̄Γₕ、∂ₕ² = 0、随伴恒等式を証明。iΘₕ を実ベクトルに適用したファイバー自己準同型の Hermite 性と表示の独立性を検証し、純次元では mathlib の実接空間に降ろす。

<details>
<summary>53 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.partial_square`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_148`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.theta_type`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.square`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.Θ`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.restrict_curvature`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.theta_change`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mixed`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.skew`](../ANNS/ChapterIII/ChernCurvatureTensor.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.tangent_hermitian`](../ANNS/ChapterIII/TangentCurvature.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.tangent_in_display`](../ANNS/ChapterIII/TangentCurvature.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.center`](../ANNS/ChapterIII/TangentCurvature.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.center_mem`](../ANNS/ChapterIII/TangentCurvature.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.onTangent`](../ANNS/ChapterIII/TangentCurvature.lean#L59)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.holOp_square`](../ANNS/ChapterIII/LocalChernCurvature.lean#L32)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_flat_hol`](../ANNS/ChapterIII/LocalChernCurvature.lean#L37)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_148`](../ANNS/ChapterIII/LocalChernCurvature.lean#L46)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_curvature_type`](../ANNS/ChapterIII/LocalChernCurvature.lean#L51)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_148_apply`](../ANNS/ChapterIII/LocalChernCurvature.lean#L56)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.mixed_chern`](../ANNS/ChapterIII/LocalChernCurvature.lean#L61)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.recover11`](../ANNS/ChapterIII/RealizeBidegree.lean#L33)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.real_omega`](../ANNS/ChapterIII/RealizeBidegree.lean#L46)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.realize11_bar`](../ANNS/ChapterIII/RealizeBidegree.lean#L56)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalTwo`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L30)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalMatrix`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L40)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalMatrix_apply`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L45)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalTwo_bar`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L48)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalTwo_scalar`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L54)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalMatrix_adj`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L61)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalMatrix_left`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L65)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalMatrix_right`](../ANNS/ChapterIII/EvaluateEndomorphism.lean#L71)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.skew_evaluation`](../ANNS/ChapterIII/EvaluatedAdjoint.lean#L31)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.times_I_hermitian`](../ANNS/ChapterIII/EvaluatedAdjoint.lean#L41)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.hermitian_vectors`](../ANNS/ChapterIII/EvaluatedAdjoint.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.imaginary`](../ANNS/ChapterIII/CurvatureOnVectors.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.imaginary_adj`](../ANNS/ChapterIII/CurvatureOnVectors.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.endomorphism`](../ANNS/ChapterIII/CurvatureOnVectors.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.endomorphism_apply`](../ANNS/ChapterIII/CurvatureOnVectors.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.on_frame`](../ANNS/ChapterIII/CurvatureOnVectors.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_hermitian`](../ANNS/ChapterIII/CurvatureOnVectors.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atMatrix`](../ANNS/ChapterIII/FiberCurvature.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber`](../ANNS/ChapterIII/FiberCurvature.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber_apply`](../ANNS/ChapterIII/FiberCurvature.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber_hermitian`](../ANNS/ChapterIII/FiberCurvature.lean#L62)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalTwo_pull`](../ANNS/ChapterIII/EvaluateTwoPull.lean#L30)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.evalMatrix_pull`](../ANNS/ChapterIII/EvaluateTwoPull.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.velocity`](../ANNS/ChapterIII/EvaluatedCocycle.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.transferMatrix`](../ANNS/ChapterIII/EvaluatedCocycle.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.change_point`](../ANNS/ChapterIII/EvaluatedCocycle.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.evaluated_change`](../ANNS/ChapterIII/EvaluatedCocycle.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber_change`](../ANNS/ChapterIII/FiberCocycle.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.velocity_self`](../ANNS/ChapterIII/FiberCocycle.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber_overlap`](../ANNS/ChapterIII/FiberCocycle.lean#L72)

</details>

## III.2.(149) · Local weights, the connection and normalized curvature of a line bundle

[直線束の局所重み、接続行列と曲率の規格化 · p. 413](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=431)

For a holomorphic frame eⱼ write aⱼ = |eⱼ|² and φⱼ = −log aⱼ. Then Γₕ = −∂φⱼ, Θₕ = ∂∂̄φⱼ and (i/2π)Θₕ = ddᶜφⱼ. The form iΘₕ is real, closed and globally defined. On each overlap log |gⱼₖ|² is pluriharmonic. Plurisubharmonic weights characterize semipositive curvature, and strictly plurisubharmonic weights characterize positive curvature. Both criteria hold in any local frame and can be checked on a cover by local frames.

aⱼ = |eⱼ|²、φⱼ = −log aⱼ とし、任意の正則局所枠に対して Γₕ = −∂φⱼ、Θₕ = ∂∂̄φⱼ、(i/2π)Θₕ = ddᶜφⱼ を導いた。iΘₕ は大域的な実閉 (1,1) 形式であり、重なりの log |gⱼₖ|² は多重調和。 p.458 の多重劣調和・狭義多重劣調和と半正・正曲率の各同値を任意の局所枠、また枠の被覆について証明。

<details>
<summary>52 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149`](../ANNS/ChapterIII/LineCurvature.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149_gamma`](../ANNS/ChapterIII/LineCurvature.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149_I`](../ANNS/ChapterIII/LineCurvature.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_harmonic`](../ANNS/ChapterIII/WeightOverlap.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_iff_curvature`](../ANNS/ChapterIII/WeightCurvature.lean#L86)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_iff_curvature`](../ANNS/ChapterIII/WeightCurvature.lean#L95)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.semipositive_iff_cover`](../ANNS/ChapterIII/WeightCover.lean#L91)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.positive_iff_cover`](../ANNS/ChapterIII/WeightCover.lean#L104)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.localWeight`](../ANNS/ChapterIII/LineCurvature.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta`](../ANNS/ChapterIII/LineCurvature.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_eq`](../ANNS/ChapterIII/LineCurvature.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_type`](../ANNS/ChapterIII/LineCurvature.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_partial`](../ANNS/ChapterIII/LineCurvature.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_change`](../ANNS/ChapterIII/LineWeight.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight`](../ANNS/ChapterIII/LineWeight.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.smooth_lengthSq`](../ANNS/ChapterIII/LineWeight.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.smooth_weight`](../ANNS/ChapterIII/LineWeight.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.φ`](../ANNS/ChapterIII/LineWeight.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.phi_apply`](../ANNS/ChapterIII/LineWeight.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.phi_real`](../ANNS/ChapterIII/LineWeight.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.exponential`](../ANNS/ChapterIII/LineWeight.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.line_unit`](../ANNS/ChapterIII/LineWeight.lean#L87)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_change`](../ANNS/ChapterIII/LinePatching.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_closed`](../ANNS/ChapterIII/LinePatching.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_real`](../ANNS/ChapterIII/LinePatching.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_bar`](../ANNS/ChapterIII/LinePatching.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvatureForm`](../ANNS/ChapterIII/LinePatching.lean#L80)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition`](../ANNS/ChapterIII/WeightOverlap.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_apply`](../ANNS/ChapterIII/WeightOverlap.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_independent`](../ANNS/ChapterIII/WeightOverlap.lean#L65)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.direction_exp`](../ANNS/ChapterIII/ScalarExponential.lean#L29)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.partial_exp`](../ANNS/ChapterIII/ScalarExponential.lean#L41)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.form_exp`](../ANNS/ChapterIII/ScalarExponential.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lengthSq_change`](../ANNS/ChapterIII/LineNorm.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.frame_ne`](../ANNS/ChapterIII/LineNorm.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.frame_span`](../ANNS/ChapterIII/LineNorm.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lengthSq`](../ANNS/ChapterIII/LineNorm.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lengthSq_coe`](../ANNS/ChapterIII/LineNorm.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lengthSq_pos`](../ANNS/ChapterIII/LineNorm.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.pair_line`](../ANNS/ChapterIII/LineNorm.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.coeff_ne`](../ANNS/ChapterIII/LineNorm.lean#L88)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_shift`](../ANNS/ChapterIII/WeightTransition.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.shifts_psh`](../ANNS/ChapterIII/WeightTransition.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_coordinates`](../ANNS/ChapterIII/WeightCurvature.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_coordinates`](../ANNS/ChapterIII/WeightCurvature.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.SemipositiveCurvature`](../ANNS/ChapterIII/WeightCurvature.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.PositiveCurvature`](../ANNS/ChapterIII/WeightCurvature.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.matrix_test`](../ANNS/ChapterIII/WeightCurvature.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_pluri`](../ANNS/ChapterIII/WeightCover.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.add_shift`](../ANNS/ChapterIII/WeightCover.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_transfer`](../ANNS/ChapterIII/WeightCover.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_transfer`](../ANNS/ChapterIII/WeightCover.lean#L83)

</details>

## III.2.(150) · Changing the metric and a global real primitive for the difference in curvature

[計量を変えたときの曲率の差と大域的な実原始形式 · p. 413](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=431)

If h′ = exp(−ψ)h, the identity (i/2π)(Θₕ′ − Θₕ) = ddᶜψ holds on every open set. The real one-form dᶜψ is a global primitive.

各開集合で (i/2π)(Θₕ′ − Θₕ) = ddᶜψ を示し、大域的な実 1 形式 dᶜψ を構成。

<details>
<summary>13 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_150`](../ANNS/ChapterIII/LineDdc.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.dcPsi_real`](../ANNS/ChapterIII/LineDdc.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psiForm`](../ANNS/ChapterIII/LineDdc.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psiForm_val`](../ANNS/ChapterIII/LineDdc.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.dcPsi`](../ANNS/ChapterIII/LineDdc.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.chernReal_apply`](../ANNS/ChapterIII/LineClosed.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.realPrimitive_formula`](../ANNS/ChapterIII/LineClosed.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.chernReal`](../ANNS/ChapterIII/LineClosed.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.realPrimitive`](../ANNS/ChapterIII/LineClosed.lean#L64)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chernScale`](../ANNS/ChapterIII/RealChernForm.lean#L32)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chernScale_conj`](../ANNS/ChapterIII/RealChernForm.lean#L34)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.normalized_real`](../ANNS/ChapterIII/RealChernForm.lean#L37)
- [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.dc_total`](../ANNS/ChapterIII/RealChernForm.lean#L42)

</details>

## III.2.(151) · Length of the coordinate frame and the complex Hessian

[座標フレームの長さと複素 Hessian · p. 414](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=432)

In the coordinate frame on the tangent bundle write a = |∂/∂z|². The connection and exterior algebra descriptions give iΘₕ = −i∂∂̄ log a, ωₕ = ia dz∧d z̄ and gₕ = 2a(dx²+dy²).

接束の座標フレームを座標微分で同定した。a = |∂/∂z|² に対して iΘₕ = −i∂∂̄ log a、ωₕ = ia dz∧d z̄、gₕ = 2a(dx²+dy²) を、束の接続と外積代数で比較する。

<details>
<summary>23 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_151`](../ANNS/ChapterIII/LineHessian.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_of_weight`](../ANNS/ChapterIII/LineHessian.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logLength`](../ANNS/ChapterIII/LineHessian.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logLength_eq`](../ANNS/ChapterIII/LineHessian.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_hessian`](../ANNS/ChapterIII/LineHessian.lean#L71)
- [`ANNS.ChapterIII.FubiniStudy.g_matrixOne`](../ANNS/ChapterIII/CurveFundamental.lean#L34)
- [`ANNS.ChapterIII.FubiniStudy.h_matrixOne`](../ANNS/ChapterIII/CurveFundamental.lean#L28)
- [`ANNS.ChapterIII.FubiniStudy.pp_matrixOne`](../ANNS/ChapterIII/CurveFundamental.lean#L41)
- [`ANNS.ChapterIII.FubiniStudy.omegaCoeff`](../ANNS/ChapterIII/CurveFundamental.lean#L47)
- [`ANNS.ChapterIII.FubiniStudy.omegaCoeff_eq`](../ANNS/ChapterIII/CurveFundamental.lean#L50)
- [`ANNS.ChapterIII.FubiniStudy.thetaCoeff`](../ANNS/ChapterIII/CurveFundamental.lean#L53)
- [`ANNS.ChapterIII.FubiniStudy.thetaCoeff_eq`](../ANNS/ChapterIII/CurveFundamental.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.curve_basis`](../ANNS/ChapterIII/CurveDisplay.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.curveDisplay`](../ANNS/ChapterIII/CurveDisplay.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.curve_base`](../ANNS/ChapterIII/CurveDisplay.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.curve_domain`](../ANNS/ChapterIII/CurveDisplay.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.curve_coeff`](../ANNS/ChapterIII/CurveDisplay.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.curvature_eq`](../ANNS/ChapterIII/CurveNormEvaluation.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.localMatrix`](../ANNS/ChapterIII/CurveNormEvaluation.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.matrix_eq`](../ANNS/ChapterIII/CurveNormEvaluation.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.real_metric`](../ANNS/ChapterIII/CurveNormEvaluation.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.fundamental`](../ANNS/ChapterIII/CurveNormEvaluation.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.curvatureAt`](../ANNS/ChapterIII/CurveNormEvaluation.lean#L64)

</details>

## III.2.(152) · Fubini–Study curvature, potential and area on the projective line

[Fubini–Study 計量の曲率、ポテンシャルと面積積分 · p. 414](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=432)

In the two standard charts, ∂/∂w = −z² ∂/∂z on the overlap and a = 1/(2π(1+|z|²)²) in the z-chart. The calculations include ω_FS = ddᶜ log(1+|z|²), the coefficients of iΘ_FS, the complex orientation, the omitted point of measure zero, inversion and integration in polar coordinates.

標準アトラスの両チャートで ∂/∂w = −z² ∂/∂z と a = 1/(2π(1+|z|²)²) を確認。ωFS = ddᶜ log(1+|z|²) および iΘFS の係数を計算し、複素向き、除外点の零測度性、反転による変数変換、極座標積分を示した。

<details>
<summary>78 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.eq_ddc`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.fs_curvature`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.tangentChart`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.omega`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L39)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.chern`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L42)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.omega_eq`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.ratio`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.chern_eq`](../ANNS/ChapterIII/ProjectiveLineCurvature.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.fs_value`](../ANNS/ChapterIII/ProjectiveLineMetric.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.reciprocal_coeff`](../ANNS/ChapterIII/ProjectiveLineMetric.lean#L32)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.tangent`](../ANNS/ChapterIII/ProjectiveLineMetric.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.fsCover`](../ANNS/ChapterIII/ProjectiveLineMetric.lean#L42)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.fs`](../ANNS/ChapterIII/ProjectiveLineMetric.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.full_target`](../ANNS/ChapterIII/ProjectiveLineMetric.lean#L61)
- [`ANNS.ChapterIII.FubiniStudy.logSection`](../ANNS/ChapterIII/CurvePotential.lean#L27)
- [`ANNS.ChapterIII.FubiniStudy.logSection_eq`](../ANNS/ChapterIII/CurvePotential.lean#L31)
- [`ANNS.ChapterIII.FubiniStudy.ddc_logSection`](../ANNS/ChapterIII/CurvePotential.lean#L36)
- [`ANNS.ChapterIII.FubiniStudy.curvature_one`](../ANNS/ChapterIII/CurvePotential.lean#L43)
- [`ANNS.ChapterIII.FubiniStudy.ddc_curve`](../ANNS/ChapterIII/CurvePotential.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.tangent_change`](../ANNS/ChapterIII/ReciprocalTangent.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.recip_derivative`](../ANNS/ChapterIII/ReciprocalTangent.lean#L32)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.axis_velocity`](../ANNS/ChapterIII/ReciprocalTangent.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.patch`](../ANNS/ChapterIII/ReciprocalCharts.lean#L33)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.recip`](../ANNS/ChapterIII/ReciprocalCharts.lean#L35)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.other_index`](../ANNS/ChapterIII/ReciprocalCharts.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.other_entry`](../ANNS/ChapterIII/ReciprocalCharts.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.other_source`](../ANNS/ChapterIII/ReciprocalCharts.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.reciprocal`](../ANNS/ChapterIII/ReciprocalCharts.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.overlap_ne`](../ANNS/ChapterIII/ReciprocalCharts.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.overlap_coord`](../ANNS/ChapterIII/ReciprocalCharts.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Space`](../ANNS/ChapterIII/PivotAxis.lean#L34)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.basis`](../ANNS/ChapterIII/PivotAxis.lean#L36)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.pureStd`](../ANNS/ChapterIII/PivotAxis.lean#L38)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.normalizedVec`](../ANNS/ChapterIII/PivotAxis.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.vector_at`](../ANNS/ChapterIII/PivotAxis.lean#L42)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.vector_away`](../ANNS/ChapterIII/PivotAxis.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.vector_sq`](../ANNS/ChapterIII/PivotAxis.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.axis`](../ANNS/ChapterIII/PivotAxis.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.axis_vector`](../ANNS/ChapterIII/PivotAxis.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.axis_window`](../ANNS/ChapterIII/PivotAxis.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.axis_chart`](../ANNS/ChapterIII/PivotAxis.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integral_eq`](../ANNS/ChapterIII/ProjectiveArea.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.ChartField`](../ANNS/ChapterIII/ProjectiveArea.lean#L38)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Consistent`](../ANNS/ChapterIII/ProjectiveArea.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.chartIntegral`](../ANNS/ChapterIII/ProjectiveArea.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integral`](../ANNS/ChapterIII/ProjectiveArea.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integral_restrict`](../ANNS/ChapterIII/ProjectiveArea.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.area_omega`](../ANNS/ChapterIII/ProjectiveArea.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.area_chern`](../ANNS/ChapterIII/ProjectiveArea.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.compatible_omega`](../ANNS/ChapterIII/ProjectiveArea.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.compatible_chern`](../ANNS/ChapterIII/ProjectiveArea.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.source_cover`](../ANNS/ChapterIII/ProjectiveInfinity.lean#L35)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.omitted`](../ANNS/ChapterIII/ProjectiveInfinity.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.affinePoint`](../ANNS/ChapterIII/ProjectiveInfinity.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.affine_chart`](../ANNS/ChapterIII/ProjectiveInfinity.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.missed_null`](../ANNS/ChapterIII/ProjectiveInfinity.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.other_point`](../ANNS/ChapterIII/ProjectiveInfinity.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.oriented`](../ANNS/ChapterIII/OrientedPlane.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.area`](../ANNS/ChapterIII/OrientedPlane.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.area_eq`](../ANNS/ChapterIII/OrientedPlane.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.area_volume`](../ANNS/ChapterIII/OrientedPlane.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.chartDensity`](../ANNS/ChapterIII/OrientedPlane.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.chartDensity_fs`](../ANNS/ChapterIII/OrientedPlane.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.plane_fs`](../ANNS/ChapterIII/OrientedPlane.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integrable_fs`](../ANNS/ChapterIII/OrientedPlane.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.punctured`](../ANNS/ChapterIII/ReciprocalIntegral.lean#L36)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.full`](../ANNS/ChapterIII/ReciprocalIntegral.lean#L38)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.inversion_image`](../ANNS/ChapterIII/ReciprocalIntegral.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.inversion_jacobian`](../ANNS/ChapterIII/ReciprocalIntegral.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.inversion_diff`](../ANNS/ChapterIII/ReciprocalIntegral.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.inversion_integral`](../ANNS/ChapterIII/ReciprocalIntegral.lean#L61)
- [`ANNS.ChapterIII.FubiniStudy.plane_mass`](../ANNS/ChapterIII/PlaneMass.lean#L50)
- [`ANNS.ChapterIII.FubiniStudy.density`](../ANNS/ChapterIII/PlaneMass.lean#L31)
- [`ANNS.ChapterIII.FubiniStudy.radial_integral`](../ANNS/ChapterIII/PlaneMass.lean#L33)
- [`ANNS.ChapterIII.FubiniStudy.formula_152`](../ANNS/ChapterIII/ThreeCoefficients.lean#L41)
- [`ANNS.ChapterIII.FubiniStudy.scale`](../ANNS/ChapterIII/ThreeCoefficients.lean#L26)
- [`ANNS.ChapterIII.FubiniStudy.scale_pos`](../ANNS/ChapterIII/ThreeCoefficients.lean#L28)
- [`ANNS.ChapterIII.FubiniStudy.fs_coeff`](../ANNS/ChapterIII/ThreeCoefficients.lean#L30)

</details>

## III.2.(153) · Sign and normalization of the Poincaré metric on the unit disc

[単位円板の Poincaré 計量の符号と定数 · p. 414](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=432)

For the real metric with coefficient 4/(1−|z|²)² on the disc, the coefficient of iΘ is −2/(1−|z|²)². On the plane a = 1/2 gives zero curvature.

単位円板上の実計量の係数が 4/(1−|z|²)² のとき iΘ の係数は −2/(1−|z|²)²。平面上では a = 1/2 から曲率が消える。

<details>
<summary>5 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.FubiniStudy.formula_153`](../ANNS/ChapterIII/ThreeCoefficients.lean#L49)
- [`ANNS.ChapterIII.FubiniStudy.flat_coeff`](../ANNS/ChapterIII/ThreeCoefficients.lean#L34)
- [`ANNS.ChapterIII.FubiniStudy.poincare_coeff`](../ANNS/ChapterIII/ThreeCoefficients.lean#L37)
- [`ANNS.ChapterIII.FubiniStudy.flat`](../ANNS/ChapterIII/ThreeCoefficients.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.Tangent.example_2_23_iii`](../ANNS/ChapterIII/PlaneAndDiskFormula.lean#L46)

</details>

## III.2.(154) · Common zeros of finitely many holomorphic functions

[有限個の正則関数の共通零点 · p. 415](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=433)

The equality of sets is expressed pointwise and compared with the zero set of the ideal generated by the sections.

集合の等式と、各点での零点条件。方程式を開集合の上の加群の切断とみなし、生成イデアルの零点とも照合する。

<details>
<summary>5 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.Atlas.formula_154`](../ANNS/ChapterIII/AnalyticZeroSet.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.zeros`](../ANNS/ChapterIII/AnalyticZeroSet.lean#L32)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.zeros_iff`](../ANNS/ChapterIII/AnalyticZeroSet.lean#L35)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.generators_vanish`](../ANNS/ChapterIII/AnalyticZeroSet.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.equations_zero_iff`](../ANNS/ChapterIII/DefiningEquations.lean#L55)

</details>

## III.2.(155) · Sections vanishing on an analytic subset

[解析的部分集合上で消える切断 · p. 415](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=433)

The membership tests for sections and germs identify the analytic subset with the support of the subspace defined by its vanishing ideal.

切断と芽の所属判定、解析的集合とその消滅イデアルによる台の一致。

<details>
<summary>5 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.Atlas.formula_155`](../ANNS/ChapterIII/AnalyticZeroSet.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.germ_vanish_iff`](../ANNS/ChapterIII/RadicalGerms.lean#L30)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.principal`](../ANNS/ChapterIII/PointEquation.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.vanishing_atPoint`](../ANNS/ChapterIII/VanishingSubspace.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.vanishing_support`](../ANNS/ChapterIII/VanishingSubspace.lean#L40)

</details>

## III.2.(156) · Support of a cokernel and the inverse image of the quotient sheaf

[加群の余核の台と商層の逆像 · p. 416](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=434)

The quotient presheaf has sections 𝒪(U)/I(U). Its sheafification is compared with the direct image, and the inverse image isomorphism is compatible with projection under adjunction. The ideal need not be radical.

商前層は各開集合で 𝒪(U)/I(U) と同型。層化と直像の比較、逆像の同型、随伴の下での射影との両立を検証。根基性を仮定しない。

<details>
<summary>13 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.formula_156`](../ANNS/ChapterIII/ClosedSubspace.lean#L30)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.support_eq`](../ANNS/ChapterIII/IdealSupport.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.quotient_sections`](../ANNS/ChapterIII/ClosedLocalLifts.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.quotientIso`](../ANNS/ChapterIII/ClosedLocalLifts.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.quotientIso_project`](../ANNS/ChapterIII/ClosedLocalLifts.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.restrictionIso`](../ANNS/ChapterIII/ClosedInverseImage.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.restrictionIso_adjoint`](../ANNS/ChapterIII/ClosedInverseImage.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.restrictionIso_project`](../ANNS/ChapterIII/ClosedInverseImage.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.stalkQuotient`](../ANNS/ChapterIII/ClosedStalk.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.stalkQuotient_mk`](../ANNS/ChapterIII/ClosedStalk.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.maximalIdeal`](../ANNS/ChapterIII/ClosedLocalRing.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.comap_maximalIdeal`](../ANNS/ChapterIII/ClosedLocalRing.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.residueField`](../ANNS/ChapterIII/ClosedObject.lean#L58)

</details>

## III.2.(157) · The vanishing ideal of a zero set germ

[零点集合の芽の消滅イデアル · p. 421](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=439)

In any complex space the germ of the zero set of an ideal in a local ring recovers the radical of that ideal. The description includes presentations by finitely many sections.

任意の複素空間上で局所環のイデアルの根基を零点集合の芽から復元する。有限個の切断による表示も含む。

<details>
<summary>3 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37`](../ANNS/ChapterIII/AnalyticSetGerms.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.zeroGerm_eq`](../ANNS/ChapterIII/AnalyticSetGerms.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.formula_157`](../ANNS/ChapterIII/GermZeroLocus.lean#L50)

</details>

## III.2.(158) · Local dimension at a point of a complex space

[複素空間の各点での局所次元 · p. 422](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=440)

The Krull dimension of the local ring defines local dimension. The dimension of the space is the supremum over its points.

局所環の Krull 次元と全空間の上限。

<details>
<summary>3 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.formula_158`](../ANNS/ChapterIII/SpaceDimension.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.localDim`](../ANNS/ChapterIII/SpaceDimension.lean#L39)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.dim`](../ANNS/ChapterIII/SpaceDimension.lean#L41)

</details>

## III.2.(159) · Dimension via reduction and minimal primes

[被約化と極小素イデアルによる次元公式 · p. 423](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=441)

The dimension of a nonzero Noetherian ring equals the dimension of its reduction and the maximum of the dimensions of its quotients by minimal primes.

非自明な Noether 環の次元は被約化の次元に等しく、極小素イデアルで割った次元の最大値となる。

<details>
<summary>2 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.formula_159`](../ANNS/ChapterIII/MinimalPrimeDimension.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.by_minimal_primes`](../ANNS/ChapterIII/MinimalPrimeDimension.lean#L45)

</details>

## III.2.(160) · Linear coordinates and a finite local projection

[座標の選択と局所有限射影 · p. 424](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=442)

After a linear change of coordinates and shrinking the domain, the projection is proper with finite fibers.

線形座標を選ぶ段階と、領域を縮小したあとの固有性・有限性。

<details>
<summary>5 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Parametrization.formula_160`](../ANNS/ChapterIII/ProjectionCoordinates.lean#L49)
- [`ANNS.ChapterIII.Parametrization.project`](../ANNS/ChapterIII/ProjectionCoordinates.lean#L28)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.theorem_2_43`](../ANNS/ChapterIII/DomainParametrization.lean#L41)
- [`ANNS.ChapterIII.Parametrization.proper_projection`](../ANNS/ChapterIII/RestrictedProjection.lean#L58)
- [`ANNS.ChapterIII.Parametrization.finite_fibre`](../ANNS/ChapterIII/RestrictedProjection.lean#L40)

</details>

## III.2.(161) · An upper bound on local dimension near a point

[局所次元の近傍での上界 · p. 428](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=446)

Local dimension at the center bounds the dimensions at all points of a sufficiently small neighborhood.

任意の点について、近傍での各点の局所次元をその点での局所次元で抑える。

<details>
<summary>2 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.formula_161`](../ANNS/ChapterIII/UpperLocalDimension.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.upper_semicontinuous`](../ANNS/ChapterIII/UpperLocalDimension.lean#L58)

</details>

## III.2.(162) · Codimension at a point of a complex space

[複素空間の点での余次元 · p. 429](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=447)

The local codimension of an analytic subset is the ambient local dimension minus the local dimension of the subset.

解析的部分集合の各点での余次元と局所次元の差。

<details>
<summary>2 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.formula_162`](../ANNS/ChapterIII/LocalCodimension.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.atPoint`](../ANNS/ChapterIII/LocalCodimension.lean#L47)

</details>

## III.2.(163) · Jacobian rank criterion for nonsingularity

[非特異性を判定するヤコビ行列の階数 · p. 429](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=447)

The differentials of local generators of the defining ideal give the rank test for nonsingularity.

イデアルを生成する局所方程式の微分から非特異性を判定する。

<details>
<summary>2 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.formula_163`](../ANNS/ChapterIII/RankCriterion.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.component_criterion`](../ANNS/ChapterIII/RankCriterion.lean#L62)

</details>

## III.2.(164) · The gradient estimate for real analytic functions

[実解析的関数の微分と関数値の差 · p. 432](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=450)

**Conditional / 仮定付き** · [local-principal-resolution](ASSUMPTIONS.md#local-principal-resolution)

Gradient.formula_164 uses the local resolution of principal ideals. The hypothesis of III.2.71 also suffices, via GradientBridge.principal_resolution. The estimate extends to finite-dimensional real normed spaces. The real line and noncritical points admit unconditional proofs.

Gradient.formula_164 は主イデアルの局所解消を仮定する。III.2.71 の主化の仮定からも GradientBridge.principal_resolution を介して導ける。一般の有限次元実ノルム空間での評価と、実直線・非臨界点での無条件の証明を含む。

<details>
<summary>7 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Gradient.formula_164`](../ANNS/ChapterIII/GradientInequality.lean#L55)
- [`ANNS.ChapterIII.Gradient.theorem_2_57`](../ANNS/ChapterIII/GradientInequality.lean#L59)
- [`ANNS.ChapterIII.Gradient.real_line`](../ANNS/ChapterIII/GradientInequality.lean#L71)
- [`ANNS.ChapterIII.Gradient.noncritical`](../ANNS/ChapterIII/GradientInequality.lean#L42)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.principal_resolution`](../ANNS/ChapterIII/PrincipalizationGradient.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.gradient_inequality`](../ANNS/ChapterIII/PrincipalizationGradient.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.theorem_2_57`](../ANNS/ChapterIII/PrincipalizationGradient.lean#L67)

</details>

## III.2.(165) · Local frames and the canonical section

[因子の局所枠と標準切断の座標 · p. 437](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=455)

Using the reciprocals of local equations as frames gives the transition functions and the local coordinates of the canonical meromorphic section.

局所方程式 fᵢ の逆数を枠に選び、枠変換と標準有理型切断の局所座標を計算する。

<details>
<summary>5 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.formula_165`](../ANNS/ChapterIII/DivisorCanonical.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.ratio`](../ANNS/ChapterIII/DivisorTransition.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.frame_change`](../ANNS/ChapterIII/DivisorTransition.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.cocycle`](../ANNS/ChapterIII/DivisorTransition.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.canonical_expansion`](../ANNS/ChapterIII/DivisorCanonical.lean#L87)

</details>

## III.2.(166) · Total transform under a point blowup

[点ブローアップの全変換と中心での消滅次数 · p. 440](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=458)

In positive dimension the coefficient of the exceptional prime divisor in the total transform equals the order at the center of any local equation.

任意の正次元で例外素因子を構成し、全変換の例外係数が任意の局所方程式の点での次数に等しいことを証明。任意のイデアルについて冪の包含を判定し、合成時の次数、直線と尖点を計算。

<details>
<summary>77 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.formula_166`](../ANNS/ChapterIII/BlowupMultiplicity.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_stalk`](../ANNS/ChapterIII/PointIdealPowers.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.at_zero`](../ANNS/ChapterIII/PointIdealPowers.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.fiber_map`](../ANNS/ChapterIII/PointIdealPowers.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.fiber_powers`](../ANNS/ChapterIII/PointIdealPowers.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Reflects`](../ANNS/ChapterIII/ReflectOrder.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Reflects.test`](../ANNS/ChapterIII/ReflectOrder.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_le`](../ANNS/ChapterIII/ReflectOrder.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.along_le`](../ANNS/ChapterIII/ReflectOrder.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Reflects.order`](../ANNS/ChapterIII/ReflectOrder.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Reflects.coeff`](../ANNS/ChapterIII/ExceptionalCoefficient.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.order_equation`](../ANNS/ChapterIII/ExceptionalCoefficient.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_add`](../ANNS/ChapterIII/ExceptionalCoefficient.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap`](../ANNS/ChapterIII/GermProbe.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.near`](../ANNS/ChapterIII/GermProbe.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.at_value`](../ANNS/ChapterIII/GermProbe.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.readHom`](../ANNS/ChapterIII/GermProbe.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.compatible`](../ANNS/ChapterIII/GermProbe.lean#L87)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.cocone`](../ANNS/ChapterIII/GermProbe.lean#L94)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.probe`](../ANNS/ChapterIII/GermProbe.lean#L102)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.probe_germ`](../ANNS/ChapterIII/GermProbe.lean#L104)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.probe_value`](../ANNS/ChapterIII/ProbeMaximal.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.max_map`](../ANNS/ChapterIII/ProbeMaximal.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.arc_order`](../ANNS/ChapterIII/ProbeMaximal.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.chartProbe`](../ANNS/ChapterIII/ChartProbe.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.chart_injective`](../ANNS/ChapterIII/ChartProbe.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.chart_surjective`](../ANNS/ChapterIII/ChartProbe.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.chartEquiv`](../ANNS/ChapterIII/ChartProbe.lean#L100)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lifted_order`](../ANNS/ChapterIII/RadialLifts.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_of_lifts`](../ANNS/ChapterIII/RadialLifts.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.fiberRay`](../ANNS/ChapterIII/LiftedRay.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.beta_ray`](../ANNS/ChapterIII/LiftedRay.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.ray_regular`](../ANNS/ChapterIII/LiftedRay.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.arc`](../ANNS/ChapterIII/LiftedRay.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.down_arc`](../ANNS/ChapterIII/LiftedRay.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.arc_zero`](../ANNS/ChapterIII/LiftedRay.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.arc_regular`](../ANNS/ChapterIII/LiftedRay.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.probeArc`](../ANNS/ChapterIII/LiftedRay.lean#L85)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_point`](../ANNS/ChapterIII/PointBlowupPowers.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.power_test`](../ANNS/ChapterIII/PointBlowupPowers.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_irreducible`](../ANNS/ChapterIII/ExceptionalPrime.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.smooth_exceptional`](../ANNS/ChapterIII/ExceptionalPrime.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_codim`](../ANNS/ChapterIII/ExceptionalPrime.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptionalPrime`](../ANNS/ChapterIII/ExceptionalPrime.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_snc`](../ANNS/ChapterIII/ExceptionalPrime.lean#L85)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Reflects.post`](../ANNS/ChapterIII/OrderTransport.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_blowdown`](../ANNS/ChapterIII/OrderTransport.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.upstairs`](../ANNS/ChapterIII/BlowdownDivisor.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional`](../ANNS/ChapterIII/BlowdownDivisor.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_fiber`](../ANNS/ChapterIII/BlowdownDivisor.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_simple`](../ANNS/ChapterIII/BlowdownDivisor.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.pointTotal`](../ANNS/ChapterIII/BlowdownDivisor.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.pointStrict`](../ANNS/ChapterIII/BlowdownDivisor.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_coefficient`](../ANNS/ChapterIII/BlowdownDivisor.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_weil`](../ANNS/ChapterIII/BlowupMultiplicity.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.order_finite`](../ANNS/ChapterIII/BlowupMultiplicity.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_formula`](../ANNS/ChapterIII/BlowupMultiplicity.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.multiplicity`](../ANNS/ChapterIII/BlowupMultiplicity.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.dimension_of_point_prime`](../ANNS/ChapterIII/PointPushforward.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_small`](../ANNS/ChapterIII/PointPushforward.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_push`](../ANNS/ChapterIII/PointPushforward.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.next_center`](../ANNS/ChapterIII/SuccessiveOrders.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.multiplicity_eq`](../ANNS/ChapterIII/SuccessiveOrders.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.positive_iff`](../ANNS/ChapterIII/SuccessiveOrders.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.coefficient_weil`](../ANNS/ChapterIII/SuccessiveOrders.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.global_transform`](../ANNS/ChapterIII/PrimeBlowup.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.singleton_transform`](../ANNS/ChapterIII/PrimeBlowup.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.prime_inverse`](../ANNS/ChapterIII/PrimeBlowup.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.cusp`](../ANNS/ChapterIII/CuspBlowup.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.dim`](../ANNS/ChapterIII/CuspBlowup.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.sigma`](../ANNS/ChapterIII/CuspBlowup.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.exc`](../ANNS/ChapterIII/CuspBlowup.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.totalD`](../ANNS/ChapterIII/CuspBlowup.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.strictD`](../ANNS/ChapterIII/CuspBlowup.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.line_order`](../ANNS/ChapterIII/CuspBlowup.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.line`](../ANNS/ChapterIII/CuspBlowup.lean#L88)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.punctured_line`](../ANNS/ChapterIII/CuspBlowup.lean#L94)

</details>

## III.2.(167) · Strict transform and pushforward

[狭義変換・全変換と Weil 因子の押し出し · p. 441](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=459)

The closure definition gives the strict transform and separates the exceptional part. The pushforward on the specified group of divisors is locally finite and is a left inverse to pullback.

閉包による狭義変換と既約成分、係数と例外部分の台、合成。原文の指定した群上での押し出しの定義、局所有限性、分解の同値条件、π_*π^* = id。

<details>
<summary>75 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.formula_167`](../ANNS/ChapterIII/DivisorPushforward.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.manifold_of_open`](../ANNS/ChapterIII/DenseRegularOpen.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.dense_regular`](../ANNS/ChapterIII/DenseRegularOpen.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.irred_closure`](../ANNS/ChapterIII/DenseRegularOpen.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.dense_map`](../ANNS/ChapterIII/DenseParametrization.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.open_irreducible`](../ANNS/ChapterIII/DenseParametrization.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict`](../ANNS/ChapterIII/StrictTransform.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_closed`](../ANNS/ChapterIII/StrictTransform.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_subset`](../ANNS/ChapterIII/StrictTransform.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_off`](../ANNS/ChapterIII/StrictTransform.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.total_set`](../ANNS/ChapterIII/StrictTransform.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.strict_image`](../ANNS/ChapterIII/StrictTransform.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.incl`](../ANNS/ChapterIII/ModificationComplement.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.open_comp`](../ANNS/ChapterIII/ModificationComplement.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.range`](../ANNS/ChapterIII/ModificationComplement.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.off_irreducible`](../ANNS/ChapterIII/ModificationComplement.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.off_image`](../ANNS/ChapterIII/ModificationComplement.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.eq_strict`](../ANNS/ChapterIII/StrictComponent.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.strict_component`](../ANNS/ChapterIII/StrictComponent.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.closure_complement`](../ANNS/ChapterIII/StrictAnalytic.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_analytic`](../ANNS/ChapterIII/StrictAnalytic.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_reduced`](../ANNS/ChapterIII/StrictAnalytic.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform`](../ANNS/ChapterIII/WeilTotalTransform.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_cartier`](../ANNS/ChapterIII/WeilTotalTransform.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_comp`](../ANNS/ChapterIII/WeilTotalTransform.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_effective`](../ANNS/ChapterIII/WeilTotalTransform.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.support_ideal`](../ANNS/ChapterIII/WeilTotalTransform.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_support`](../ANNS/ChapterIII/WeilTotalTransform.lean#L85)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.pair_pull`](../ANNS/ChapterIII/TransformOpen.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_open`](../ANNS/ChapterIII/TransformOpen.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_compare`](../ANNS/ChapterIII/TransformOpen.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Small`](../ANNS/ChapterIII/NoPrimeAtPoints.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_dimension`](../ANNS/ChapterIII/NoPrimeAtPoints.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.irred_finite`](../ANNS/ChapterIII/NoPrimeAtPoints.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.finite_small`](../ANNS/ChapterIII/NoPrimeAtPoints.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.surface_small`](../ANNS/ChapterIII/NoPrimeAtPoints.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.single_effective`](../ANNS/ChapterIII/StrictPrime.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.single_support`](../ANNS/ChapterIII/StrictPrime.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_prime`](../ANNS/ChapterIII/StrictPrime.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.liftPrime`](../ANNS/ChapterIII/StrictPrime.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_image`](../ANNS/ChapterIII/StrictPrime.lean#L80)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_injective`](../ANNS/ChapterIII/StrictPrime.lean#L84)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Exceptional`](../ANNS/ChapterIII/StrictPrime.lean#L90)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_nonexceptional`](../ANNS/ChapterIII/StrictPrime.lean#L93)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.common`](../ANNS/ChapterIII/StrictMultiplicity.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.over_iff`](../ANNS/ChapterIII/StrictMultiplicity.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.over_exists`](../ANNS/ChapterIII/StrictMultiplicity.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_coeff`](../ANNS/ChapterIII/StrictMultiplicity.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.zero_off`](../ANNS/ChapterIII/StrictMultiplicity.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.discard`](../ANNS/ChapterIII/StrictDivisors.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strictDivisor`](../ANNS/ChapterIII/StrictDivisors.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_coeff`](../ANNS/ChapterIII/StrictDivisors.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_at`](../ANNS/ChapterIII/StrictDivisors.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_else`](../ANNS/ChapterIII/StrictDivisors.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_support`](../ANNS/ChapterIII/StrictDivisors.lean#L85)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.admissible_push`](../ANNS/ChapterIII/PushCoefficients.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.readBack`](../ANNS/ChapterIII/PushCoefficients.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.read_coeff`](../ANNS/ChapterIII/PushCoefficients.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.read_total`](../ANNS/ChapterIII/PushCoefficients.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.read_strict`](../ANNS/ChapterIII/PushCoefficients.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.read_exceptional`](../ANNS/ChapterIII/PushCoefficients.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.read_add`](../ANNS/ChapterIII/PushCoefficients.lean#L84)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.push_total`](../ANNS/ChapterIII/DivisorPushforward.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.decomposition`](../ANNS/ChapterIII/DivisorPushforward.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.pushDomain`](../ANNS/ChapterIII/DivisorPushforward.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.pushforward`](../ANNS/ChapterIII/DivisorPushforward.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_mem`](../ANNS/ChapterIII/DivisorPushforward.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.total_mem`](../ANNS/ChapterIII/DivisorPushforward.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_mem`](../ANNS/ChapterIII/DivisorPushforward.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_comp`](../ANNS/ChapterIII/StrictComposition.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.read_comp`](../ANNS/ChapterIII/StrictComposition.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_comp`](../ANNS/ChapterIII/StrictComposition.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_support`](../ANNS/ChapterIII/StrictSupport.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_single`](../ANNS/ChapterIII/StrictSingle.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_ne_total`](../ANNS/ChapterIII/StrictSingle.lean#L61)

</details>

## III.2.(168) · Extended ideal and effective divisor

[拡大イデアルと有効 Cartier 因子のイデアル層の等式 · p. 441](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=459)

Given a log resolution, the extended ideal is the ideal sheaf of a unique effective Cartier divisor with simple normal crossings. The local monomial expression keeps the positive exponents. This identity assumes a given resolution and makes no claim that one exists.

与えられた対数解消に対し、拡大イデアルが単純正規交差をもつ一意な有効 Cartier 因子のイデアル層に等しいことを示す。局所単項式の正の指数を保つ。ここでは解消の存在は主張しない。

<details>
<summary>18 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.formula_168`](../ANNS/ChapterIII/LogResolution.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.effective_iff_principalized`](../ANNS/ChapterIII/EffectiveResolution.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.cartier`](../ANNS/ChapterIII/EffectiveResolution.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.support`](../ANNS/ChapterIII/LogResolution.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.exceptional`](../ANNS/ChapterIII/LogResolution.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LogResolution.monomial`](../ANNS/ChapterIII/LogResolution.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.monomial_at`](../ANNS/ChapterIII/MonomialIdeal.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.monomial_opens`](../ANNS/ChapterIII/MonomialIdeal.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocallyPrincipal.cartier`](../ANNS/ChapterIII/IdealDivisorCorrespondence.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_iff_cartier`](../ANNS/ChapterIII/IdealDivisorCorrespondence.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.correspondence`](../ANNS/ChapterIII/IdealDivisorCorrespondence.lean#L89)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DefinesIdeal`](../ANNS/ChapterIII/Principalization.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DefinesIdeal.invertible`](../ANNS/ChapterIII/Principalization.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DefinesIdeal.support`](../ANNS/ChapterIII/Principalization.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DefinesIdeal.unique`](../ANNS/ChapterIII/Principalization.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.principalized_iff`](../ANNS/ChapterIII/Principalization.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Principalized.monomial`](../ANNS/ChapterIII/Principalization.lean#L84)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_support`](../ANNS/ChapterIII/ExtendedOperations.lean#L66)

</details>

## III.2.(169) · The exceptional coefficients 2, 3 and 6 for the cusp

[尖点の全変換の例外係数 2, 3, 6 · p. 444](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=462)

The total transform under the three specified blowups agrees with the Weil divisor and the extended ideal. Pushing forward recovers the original divisor.

選んだ 3 つの中心の合成写像について Weil 因子・拡大イデアルとの一致を示し、押し出しで元の因子を回収する。

<details>
<summary>19 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.formula_169`](../ANNS/ChapterIII/CuspTotalTransform.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.total_eq`](../ANNS/ChapterIII/CuspTotalTransform.lean#L53)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.first_divisor`](../ANNS/ChapterIII/CuspPrimeTransforms.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.second_divisor`](../ANNS/ChapterIII/CuspPrimeTransforms.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.third_divisor`](../ANNS/ChapterIII/CuspPrimeTransforms.lean#L79)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.tangent_order`](../ANNS/ChapterIII/CuspOrders.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.triple_order`](../ANNS/ChapterIII/CuspOrders.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.coefficients`](../ANNS/ChapterIII/CuspOrders.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.uv`](../ANNS/ChapterIII/CuspEquations.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.st`](../ANNS/ChapterIII/CuspEquations.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.ab`](../ANNS/ChapterIII/CuspEquations.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.cd`](../ANNS/ChapterIII/CuspEquations.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.rt`](../ANNS/ChapterIII/CuspEquations.lean#L88)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.alpha_beta`](../ANNS/ChapterIII/CuspEquations.lean#L94)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.pulled_ideal`](../ANNS/ChapterIII/CuspResolution.lean#L89)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_cusp`](../ANNS/ChapterIII/CuspPushforward.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_contracted`](../ANNS/ChapterIII/CuspPushforward.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_exceptional`](../ANNS/ChapterIII/CuspPushforward.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_composite`](../ANNS/ChapterIII/CuspPushforward.lean#L82)

</details>

## III.2.(170) · The exact sequence for the sheaf of pluriharmonic functions

[定数層、正則・反正則関数の直和と多重調和関数の層の短完全列 · p. 446](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=464)

The short exact sequence uses the constant sheaf and the direct sum of the holomorphic and antiholomorphic sheaves. The results include the universal property of the direct sum, the underlying additive sequence and failure of closure under holomorphic multiplication in positive dimension.

複素ベクトル空間の層の短完全列と直和の普遍性。構造層の加法層との比較、加法群版、正の次元で正則関数倍に閉じない例も含む。

<details>
<summary>45 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.formula_170`](../ANNS/ChapterIII/HarmonicSequenceExact.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.sequence`](../ANNS/ChapterIII/HarmonicSequenceExact.lean#L35)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.additive`](../ANNS/ChapterIII/HarmonicSequenceExact.lean#L40)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.additive_short`](../ANNS/ChapterIII/HarmonicSequenceExact.lean#L45)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.direct_bilimit`](../ANNS/ChapterIII/HarmonicBiproduct.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.GermCondition.linear`](../ANNS/ChapterIII/HarmonicBiproduct.lean#L34)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.direct`](../ANNS/ChapterIII/HarmonicBiproduct.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.hol_eq`](../ANNS/ChapterIII/HarmonicSheaves.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.constants`](../ANNS/ChapterIII/HarmonicSheaves.lean#L34)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.anti_smul`](../ANNS/ChapterIII/HarmonicSheaves.lean#L38)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.anti_add`](../ANNS/ChapterIII/HarmonicSheaves.lean#L44)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.hol`](../ANNS/ChapterIII/HarmonicSheaves.lean#L49)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.anti`](../ANNS/ChapterIII/HarmonicSheaves.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.pairs`](../ANNS/ChapterIII/HarmonicSheaves.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.pluriharmonic`](../ANNS/ChapterIII/HarmonicSheaves.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.Atlas.not_closed_mul`](../ANNS/ChapterIII/HarmonicNonModule.lean#L36)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal`](../ANNS/ChapterIII/LinearLocalSections.lean#L33)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.sections`](../ANNS/ChapterIII/LinearLocalSections.lean#L41)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.restrict`](../ANNS/ChapterIII/LinearLocalSections.lean#L47)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.presheaf`](../ANNS/ChapterIII/LinearLocalSections.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.sheaf`](../ANNS/ChapterIII/LinearLocalSections.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.ab`](../ANNS/ChapterIII/LinearLocalSections.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.applyLinear`](../ANNS/ChapterIII/LinearLocalSections.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.map`](../ANNS/ChapterIII/LinearLocalSections.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.LinearLocal.abMap`](../ANNS/ChapterIII/LinearLocalSections.lean#L79)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.GermCondition`](../ANNS/ChapterIII/GermwiseSubmodule.lean#L32)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.GermCondition.extZero`](../ANNS/ChapterIII/GermwiseSubmodule.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.GermCondition.extZero_eq`](../ANNS/ChapterIII/GermwiseSubmodule.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.GermCondition.isSection`](../ANNS/ChapterIII/GermwiseSubmodule.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.GermCondition.section_iff`](../ANNS/ChapterIII/GermwiseSubmodule.lean#L50)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.GermCondition.functions`](../ANNS/ChapterIII/GermwiseSubmodule.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.linear_exact_of_sections`](../ANNS/ChapterIII/ModuleSectionsExact.lean#L33)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.ι`](../ANNS/ChapterIII/HarmonicArrows.lean#L34)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.q`](../ANNS/ChapterIII/HarmonicArrows.lean#L35)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.local_ext`](../ANNS/ChapterIII/HarmonicArrows.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.ι_mem`](../ANNS/ChapterIII/HarmonicArrows.lean#L46)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.q_mem`](../ANNS/ChapterIII/HarmonicArrows.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.inc`](../ANNS/ChapterIII/HarmonicArrows.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.add`](../ANNS/ChapterIII/HarmonicArrows.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.abInc`](../ANNS/ChapterIII/HarmonicArrows.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.abAdd`](../ANNS/ChapterIII/HarmonicArrows.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.q_ι`](../ANNS/ChapterIII/HarmonicArrows.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.ι_injective`](../ANNS/ChapterIII/HarmonicKernel.lean#L34)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.pair_kernel`](../ANNS/ChapterIII/HarmonicKernel.lean#L37)
- [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.q_local`](../ANNS/ChapterIII/HarmonicKernel.lean#L60)

</details>

## III.2.(171) · Extended means on affine disks

[アフィン円板での拡張平均と有限な中心での積分 · p. 446](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=464)

The infimum of the averages of lower truncations allows −∞. A finite value at the center gives finiteness almost everywhere on the circle, integrability and the ordinary mean inequality.

下側切断の平均の下限により −∞ を許す。中心が有限なら円周上でほとんど至る所有限となり通常の積分が存在し、同じ不等式を満たす。

<details>
<summary>4 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Plurisubharmonic.formula_171_finite`](../ANNS/ChapterIII/AffineExtendedMean.lean#L42)
- [`ANNS.ChapterIII.Plurisubharmonic.disk_extended_iff`](../ANNS/ChapterIII/AffineExtendedMean.lean#L32)
- [`ANNS.ChapterIII.Plurisubharmonic.boundary`](../ANNS/ChapterIII/AffineExtendedMean.lean#L25)
- [`ANNS.ChapterIII.Plurisubharmonic.extendedMean`](../ANNS/ChapterIII/AffineExtendedMean.lean#L28)

</details>

## III.2.(172) · Integration over the regular locus and absolute convergence

[正則部分での積分と絶対収束 · p. 453](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=471)

Given a proper modification from a complex manifold that is an isomorphism over the regular locus, integration in real charts with a finite partition characterizes the current. Each term is absolutely integrable. The argument does not require a general resolution theorem.

正則部分の実チャートと有限分割で積分を表示。全ての項の絶対可積分性と、その公式による特徴付け。

<details>
<summary>10 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.formula_172`](../ANNS/ChapterIII/CompareIntegration.lean#L52)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.formula_172_iff`](../ANNS/ChapterIII/AnalyticIntegration.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_integrable`](../ANNS/ChapterIII/RegularIntegrationFormula.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_sum`](../ANNS/ChapterIII/RegularIntegrationFormula.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.absolute`](../ANNS/ChapterIII/RegularIntegrationFormula.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.computes_iff`](../ANNS/ChapterIII/IntegrationCharacterization.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.param_conull`](../ANNS/ChapterIII/RegularIntegrationChart.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Computes`](../ANNS/ChapterIII/IntegrationCharacterization.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.param`](../ANNS/ChapterIII/RegularIntegrationChart.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.param_image`](../ANNS/ChapterIII/RegularIntegrationChart.lean#L78)

</details>

## III.2.(173) · The Lelong–Poincaré identity for ddᶜ log |f|²

[ddᶜ log |f|²、i∂∂̄/(2π) と T_div(f) の一致 · p. 454](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=472)

For a holomorphic f whose germ is nonzero at every point, assume the divisor current of III.2.98 is given. Its local coefficients are uniquely determined by testing, and both ddᶜ log |f|² and (i/2π)∂∂̄ log |f|² give these coefficients. This comparison requires no resolution theorem.

III.2.98 の積分カレントが与えられれば、その局所係数は一意。テスト作用の一致と ddᶜ の二通りの表示に解消の存在仮定は不要。

<details>
<summary>7 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_173`](../ANNS/ChapterIII/LelongPoincareIdentity.lean#L90)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_identity`](../ANNS/ChapterIII/LelongPoincareIdentity.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_matches`](../ANNS/ChapterIII/LelongPoincareIdentity.lean#L80)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.unique_coefficients`](../ANNS/ChapterIII/LelongPoincareIdentity.lean#L100)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Matches`](../ANNS/ChapterIII/ChartCurrentMatching.lean#L84)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Matches.unique`](../ANNS/ChapterIII/ChartCurrentMatching.lean#L93)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.logDistribution`](../ANNS/ChapterIII/ProjectionLogFormula.lean#L62)

</details>

## III.2.(174) · The Lelong number as the optimal logarithmic coefficient

[対数極との比較による上限と最適係数 · p. 456](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=474)

Take the supremum of c ≥ 0 such that u(y) ≤ c log ‖y − x‖² + M uniformly on a punctured neighborhood. In positive dimension, if u is plurisubharmonic near x and finite on a dense set there, the admissible coefficients form the closed interval from zero to the Lelong number.

穿孔近傍での一様な上界を用いる。正の次元で係数全体が閉区間であることも証明。

<details>
<summary>25 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.formula_174`](../ANNS/ChapterIII/LelongRates.lean#L32)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.number`](../ANNS/ChapterIII/LelongRates.lean#L30)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Rate`](../ANNS/ChapterIII/LelongRates.lean#L25)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid`](../ANNS/ChapterIII/FiniteLelongNumber.lean#L25)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.interval`](../ANNS/ChapterIII/OptimalLogRate.lean#L59)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.greatest`](../ANNS/ChapterIII/OptimalLogRate.lean#L50)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.finite`](../ANNS/ChapterIII/FiniteLelongNumber.lean#L55)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.invariant`](../ANNS/ChapterIII/RateInvariance.lean#L50)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.logSqDist`](../ANNS/ChapterIII/LelongRates.lean#L22)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.rates`](../ANNS/ChapterIII/LelongRates.lean#L28)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.log_lt`](../ANNS/ChapterIII/LelongRates.lean#L36)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.eventually_log_lt`](../ANNS/ChapterIII/LelongRates.lean#L40)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Rate.mono`](../ANNS/ChapterIII/LelongRates.lean#L46)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Rate.of_le`](../ANNS/ChapterIII/LelongRates.lean#L53)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.zero_rate`](../ANNS/ChapterIII/LelongRates.lean#L61)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Window.sharp`](../ANNS/ChapterIII/OptimalLogRate.lean#L24)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.attained`](../ANNS/ChapterIII/OptimalLogRate.lean#L39)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.iff`](../ANNS/ChapterIII/OptimalLogRate.lean#L53)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.zero`](../ANNS/ChapterIII/FiniteLelongNumber.lean#L28)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.near`](../ANNS/ChapterIII/FiniteLelongNumber.lean#L34)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Window.ceiling`](../ANNS/ChapterIII/FiniteLelongNumber.lean#L45)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Rate.le`](../ANNS/ChapterIII/FiniteLelongNumber.lean#L61)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.nonneg`](../ANNS/ChapterIII/FiniteLelongNumber.lean#L64)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.coordinate_change`](../ANNS/ChapterIII/RateInvariance.lean#L34)
- [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Rate.precomp`](../ANNS/ChapterIII/RateInvariance.lean#L24)

</details>

## III.2.(175) · The weak sum of hypersurface currents and the residual current

[超曲面成分の弱和と残余、任意の番号付けと絶対収束 · p. 457](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=475)

Given the decomposition conditions and the integration currents, the hypersurface series sums to the original current minus its residual part on each test form. Any bijection indexing the nonzero terms gives the same sum. Absolute convergence holds in positive dimension. See III.2.103 for existence.

分解の条件および積分カレントから、実際の試験形式上で弱和を証明。零でない係数のみを集め、任意の全単射で番号を付け替えられる。

<details>
<summary>10 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.formula_175`](../ANNS/ChapterIII/SiuExpansion.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.IsDecomposition`](../ANNS/ChapterIII/SiuExpansion.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.IsDecomposition.weak`](../ANNS/ChapterIII/SiuExpansion.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.IsDecomposition.absolute`](../ANNS/ChapterIII/SiuConstruction.lean#L87)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.IsDecomposition.reindex`](../ANNS/ChapterIII/SiuIdentification.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.IsDecomposition.active`](../ANNS/ChapterIII/SiuExpansion.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.WeakSum`](../ANNS/ChapterIII/DivisorialSeries.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.formula_on_support`](../ANNS/ChapterIII/ActiveSiuTerms.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Decomposition`](../ANNS/ChapterIII/SiuExpansion.lean#L54)
- [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.OnSupport`](../ANNS/ChapterIII/ActiveSiuTerms.lean#L58)

</details>

## III.2.(176) · Two formal Laplacians and the curvature operator

[二種類の形式 Laplacian と曲率作用素 · p. 459](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=477)

The formulas express the two Laplacians in terms of ∂̄, ∂ₕ and their formal adjoints. The action of the curvature in (148) equals the anticommutator of the two degree-one operators ∂ₕ and ∂̄.

微分式を定義し、(148) で構成した曲率の作用が次数 1 の二作用素の反交換子に等しいことを示す。

<details>
<summary>7 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_176`](../ANNS/ChapterIII/FormalLaplacians.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvature_bracket`](../ANNS/ChapterIII/FormalLaplacians.lean#L87)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.box`](../ANNS/ChapterIII/FormalLaplacians.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.boxPrime`](../ANNS/ChapterIII/FormalLaplacians.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano`](../ANNS/ChapterIII/FormalLaplacians.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_square`](../ANNS/ChapterIII/FormalLaplacians.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_square`](../ANNS/ChapterIII/FormalLaplacians.lean#L81)

</details>

## III.2.(177) · The Bochner–Kodaira–Nakano identity

[Bochner–Kodaira–Nakano 恒等式 · p. 459](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=477)

For a Kähler metric the two Laplacians differ by the Nakano curvature operator on smooth bundle-valued forms of mixed degree on any open set. The identity requires no support condition.

滑らかな混合形式の空間上の作用素等式を任意の開集合で証明した。

<details>
<summary>4 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_177`](../ANNS/ChapterIII/NakanoIdentity.lean#L63)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano_action`](../ANNS/ChapterIII/NakanoIdentity.lean#L69)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.graded_jacobi`](../ANNS/ChapterIII/NakanoAlgebra.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.nakano_algebra`](../ANNS/ChapterIII/NakanoAlgebra.lean#L41)

</details>

## III.2.(178) · A curvature lower bound for the ∂̄ energy of compactly supported forms

[コンパクト台の ∂̄ エネルギーと曲率の下界 · p. 459](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=477)

On a Kähler manifold the integrated curvature quadratic form bounds the ∂̄ energy from below for compactly supported forms. The full identity retains the squared norms of ∂ₕ and its formal adjoint applied to the form.

コンパクト台では ∂ₕ 側の二項を残した等式も示す。曲率項は積分した二次形式として比較する。

<details>
<summary>9 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178`](../ANNS/ChapterIII/NakanoEstimate.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.energy_identity`](../ANNS/ChapterIII/NakanoEstimate.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.estimate_real`](../ANNS/ChapterIII/NakanoEstimate.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2Norm`](../ANNS/ChapterIII/FormalEnergy.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formal_energy`](../ANNS/ChapterIII/FormalEnergy.lean#L84)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.box_energy`](../ANNS/ChapterIII/FormalEnergy.lean#L93)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.boxPrime_energy`](../ANNS/ChapterIII/FormalEnergy.lean#L98)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2_nonneg`](../ANNS/ChapterIII/FormalEnergy.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2_self`](../ANNS/ChapterIII/FormalEnergy.lean#L72)

</details>

## III.2.(179) · The four Kähler identities

[四つの Kähler 恒等式 · p. 460](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=478)

The proof computes first derivatives in normal coordinates for the base metric and applies the commutator formula for a (1,0)-form to each entry of the connection matrix.

基底計量の正規座標で一階微分を計算し、接続行列の各成分に (1,0) 形式の交換公式を適用する。

<details>
<summary>42 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_179`](../ANNS/ChapterIII/FourKahlerIdentities.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.raise_hol`](../ANNS/ChapterIII/FourKahlerIdentities.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_hol`](../ANNS/ChapterIII/GlobalKahlerBrackets.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.raise_anti`](../ANNS/ChapterIII/FourKahlerIdentities.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_anti`](../ANNS/ChapterIII/GlobalKahlerBrackets.lean#L77)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.bracket_one_form`](../ANNS/ChapterIII/LefschetzLetters.lean#L43)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.normal_dolbeault`](../ANNS/ChapterIII/NormalKahlerBrackets.lean#L39)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.normal_connection_term`](../ANNS/ChapterIII/NormalKahlerBrackets.lean#L55)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.normal_hol`](../ANNS/ChapterIII/NormalConnectionBrackets.lean#L35)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.normal_anti`](../ANNS/ChapterIII/NormalConnectionBrackets.lean#L46)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.grade_letter`](../ANNS/ChapterIII/HodgeLetterSign.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.move_grade`](../ANNS/ChapterIII/HodgeLetterSign.lean#L46)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.hodge_eh`](../ANNS/ChapterIII/HodgeLetterSign.lean#L60)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.hodge_ea`](../ANNS/ChapterIII/HodgeLetterSign.lean#L70)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.delta`](../ANNS/ChapterIII/FormCoefficientJet.lean#L30)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.delta_pure`](../ANNS/ChapterIII/FormCoefficientJet.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.delta_component`](../ANNS/ChapterIII/FormCoefficientJet.lean#L37)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.delta_sum`](../ANNS/ChapterIII/FormCoefficientJet.lean#L48)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.scalar_stationary`](../ANNS/ChapterIII/FormCoefficientJet.lean#L56)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.delta_operator`](../ANNS/ChapterIII/NormalSymbolAction.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.lower_one`](../ANNS/ChapterIII/NormalSymbolAction.lean#L52)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.eval_hodge`](../ANNS/ChapterIII/NormalSymbolAction.lean#L57)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.eval_lower`](../ANNS/ChapterIII/NormalSymbolAction.lean#L63)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.bracket_hol`](../ANNS/ChapterIII/LefschetzLetters.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.bracket_anti`](../ANNS/ChapterIII/LefschetzLetters.lean#L37)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.phaseK`](../ANNS/ChapterIII/NormalKahlerBrackets.lean#L35)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.local_zero`](../ANNS/ChapterIII/NormalDisplayTest.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.normal_test`](../ANNS/ChapterIII/NormalDisplayTest.lean#L83)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.hodge_up`](../ANNS/ChapterIII/StarLefschetzExchange.lean#L30)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.metric_star_up`](../ANNS/ChapterIII/StarLefschetzExchange.lean#L37)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.metric_star_down`](../ANNS/ChapterIII/StarLefschetzExchange.lean#L43)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.sign_twice`](../ANNS/ChapterIII/KahlerDuality.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_bracket`](../ANNS/ChapterIII/KahlerDuality.lean#L39)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.star_up`](../ANNS/ChapterIII/GlobalStarExchange.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.star_down`](../ANNS/ChapterIII/GlobalStarExchange.lean#L78)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_odd`](../ANNS/ChapterIII/GlobalStarExchange.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_odd`](../ANNS/ChapterIII/GlobalStarExchange.lean#L91)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.omega_type`](../ANNS/ChapterIII/LefschetzBidegrees.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.wedge_type`](../ANNS/ChapterIII/LefschetzBidegrees.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.unstar_type`](../ANNS/ChapterIII/LefschetzBidegrees.lean#L85)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_type`](../ANNS/ChapterIII/LefschetzBidegrees.lean#L92)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_zero`](../ANNS/ChapterIII/LefschetzBidegrees.lean#L102)

</details>

## III.2.(180) · The weak ∂̄ equation and a uniform squared-norm estimate

[弱い ∂̄ 方程式と一様な二乗ノルム評価 · p. 461](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=479)

On a complete Kähler manifold with a uniform curvature bound c > 0, weakly closed L² data u of type (p,q+1) admit a solution f with ‖f‖² ≤ ‖u‖²/c. The weak equation is expressed by pairings with all smooth compactly supported test sections.

正次数を q+1 と書く。弱方程式を任意のコンパクト台の滑らかなテスト切断との内積に展開した。

<details>
<summary>12 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_180`](../ANNS/ChapterIII/CompleteKahlerExistence.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_107`](../ANNS/ChapterIII/CompleteKahlerExistence.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weak_iff`](../ANNS/ChapterIII/DistributionalDolbeault.lean#L82)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.compact_existence`](../ANNS/ChapterIII/CompleteKahlerExistence.lean#L88)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dolbeault`](../ANNS/ChapterIII/DistributionalDolbeault.lean#L79)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dolbeault_closed`](../ANNS/ChapterIII/DistributionalDolbeault.lean#L92)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.uniform_on_kernel`](../ANNS/ChapterIII/SolveDolbeaultUniform.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.uniform_of_core`](../ANNS/ChapterIII/SolveDolbeaultUniform.lean#L75)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dolbeaultPair`](../ANNS/ChapterIII/DistributionalDolbeault.lean#L67)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dolbeault_dense`](../ANNS/ChapterIII/DistributionalDolbeault.lean#L88)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.smooth_in_domain`](../ANNS/ChapterIII/DistributionalDolbeault.lean#L95)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dolbeault_complex`](../ANNS/ChapterIII/DistributionalDolbeault.lean#L99)

</details>

## III.2.(181) · A weighted inner product estimate on the kernel of ∂̄

[閉核上の重み付き内積評価 · p. 461](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=479)

On a complete Kähler manifold with positive curvature bound c(x), assume |u|²/c is integrable. For v in the kernel of ∂̄ and the domain of its Hilbert adjoint, |⟨v,u⟩| is bounded by ‖∂̄*v‖ times the square root of the integral of |u|²/c.

Hilbert 随伴の定義域と閉核の共通部分で、右辺の積分の平方根を用いる。

<details>
<summary>13 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_181`](../ANNS/ChapterIII/CompleteKahlerWeight.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.cost_181`](../ANNS/ChapterIII/CompleteKahlerWeight.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.remark_2_108`](../ANNS/ChapterIII/CompleteKahlerWeight.lean#L90)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.minimal_solution`](../ANNS/ChapterIII/CompleteKahlerWeight.lean#L96)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverse_solution`](../ANNS/ChapterIII/CompleteKahlerWeight.lean#L101)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.ingredient_181`](../ANNS/ChapterIII/SolveDolbeaultWeighted.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Cost`](../ANNS/ChapterIII/CurvatureCost.lean#L80)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.cost_estimate`](../ANNS/ChapterIII/CurvatureCost.lean#L87)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weighted_of_core`](../ANNS/ChapterIII/SolveDolbeaultWeighted.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.minimal_of_core`](../ANNS/ChapterIII/SolveDolbeaultWeighted.lean#L83)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.charge`](../ANNS/ChapterIII/CurvatureCost.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.charge_integrable`](../ANNS/ChapterIII/CurvatureCost.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.charge_energy`](../ANNS/ChapterIII/CurvatureCost.lean#L72)

</details>

## III.2.(182) · Independence of the base metric for the density of (n,0)-forms

[標準束値の密度が底計量によらないこと · p. 462](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=480)

The density identity holds for bundles of any rank. Currents with locally L² coefficients have locally integrable density. For a line bundle the coordinate expression is |f|² exp(−φ) in a frame of weight φ.

一般階数の (n,0) 型での密度の恒等式。局所 L² 係数のカレントでも局所可積分、直線束では重みによる表示を得る。

<details>
<summary>36 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182`](../ANNS/ChapterIII/CanonicalBundlePairing.lean#L80)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_metric_independent`](../ANNS/ChapterIII/CanonicalBundlePairing.lean#L91)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_current`](../ANNS/ChapterIII/CanonicalCurrentDensity.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_line`](../ANNS/ChapterIII/CanonicalWeightFormula.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_line_form`](../ANNS/ChapterIII/CanonicalWeightFormula.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.density_182`](../ANNS/ChapterIII/CanonicalCurrentDensity.lean#L84)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.LocalSquare`](../ANNS/ChapterIII/LocalQuadraticDensity.lean#L32)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.local_density`](../ANNS/ChapterIII/LocalQuadraticDensity.lean#L55)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_values`](../ANNS/ChapterIII/CanonicalBundlePairing.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.scalar_pair_values`](../ANNS/ChapterIII/CanonicalBundlePairing.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.metric_weight_entry`](../ANNS/ChapterIII/CanonicalWeightFormula.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gramOn`](../ANNS/ChapterIII/CanonicalCurrentDensity.lean#L59)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gramOn_eq`](../ANNS/ChapterIII/CanonicalCurrentDensity.lean#L62)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gramOn_continuous`](../ANNS/ChapterIII/CanonicalCurrentDensity.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gramOn_pos`](../ANNS/ChapterIII/CanonicalCurrentDensity.lean#L68)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.topVector`](../ANNS/ChapterIII/TopDegreeDensity.lean#L29)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.topVector_type`](../ANNS/ChapterIII/TopDegreeDensity.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.top_vector_exists`](../ANNS/ChapterIII/TopDegreeDensity.lean#L35)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.top_det_cancel`](../ANNS/ChapterIII/TopDegreeDensity.lean#L40)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_matrix`](../ANNS/ChapterIII/TopDegreeDensity.lean#L47)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_line`](../ANNS/ChapterIII/TopDegreeDensity.lean#L55)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.full_unique`](../ANNS/ChapterIII/CanonicalBlade.lean#L29)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dzStar`](../ANNS/ChapterIII/CanonicalBlade.lean#L36)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_blade`](../ANNS/ChapterIII/CanonicalBlade.lean#L38)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_type`](../ANNS/ChapterIII/CanonicalBlade.lean#L46)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_norm`](../ANNS/ChapterIII/CanonicalBlade.lean#L50)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_pair`](../ANNS/ChapterIII/CanonicalBlade.lean#L53)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.top_scalar`](../ANNS/ChapterIII/CanonicalBlade.lean#L58)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_pull`](../ANNS/ChapterIII/CanonicalCancellation.lean#L29)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.top_pull`](../ANNS/ChapterIII/CanonicalCancellation.lean#L37)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_cancel`](../ANNS/ChapterIII/CanonicalCancellation.lean#L42)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_volume`](../ANNS/ChapterIII/CanonicalCancellation.lean#L47)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_star`](../ANNS/ChapterIII/CanonicalCancellation.lean#L54)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_metric_star`](../ANNS/ChapterIII/CanonicalCancellation.lean#L65)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.mixed_density`](../ANNS/ChapterIII/LocalQuadraticDensity.lean#L36)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.coordinateDensity`](../ANNS/ChapterIII/LocalQuadraticDensity.lean#L52)

</details>

## III.2.(183) · Eigenvalues of the curvature operator in a diagonalizing coframe

[対角化した余標構での曲率作用素の固有値 · p. 462](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=480)

For a line bundle, the eigenvalue on a monomial is the sum over its holomorphic indices plus the sum over its antiholomorphic indices minus the sum of all curvature eigenvalues. Projections detect the presence of each index.

各添字を含むかを射影で数え、正則・反正則の二つの和から全固有値の和を引く。

<details>
<summary>21 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_183`](../ANNS/ChapterIII/CurvatureEigenExercise.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_109`](../ANNS/ChapterIII/CurvatureEigenExercise.lean#L76)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano_monomial`](../ANNS/ChapterIII/CurvatureEigenExercise.lean#L93)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_eigenvector`](../ANNS/ChapterIII/DiagonalNakano.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.chargeOf`](../ANNS/ChapterIII/DiagonalNakano.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.sum_selected`](../ANNS/ChapterIII/DiagonalNakano.lean#L45)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.chargeOf_top`](../ANNS/ChapterIII/DiagonalNakano.lean#L61)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.occupation`](../ANNS/ChapterIII/NakanoCountingSlots.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.rank_one_action`](../ANNS/ChapterIII/ChernLineOperator.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.line_apply`](../ANNS/ChapterIII/ChernLineOperator.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.monomial_action`](../ANNS/ChapterIII/ChernLineOperator.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.fiber_scale`](../ANNS/ChapterIII/ChernLineOperator.lean#L90)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.selected`](../ANNS/ChapterIII/DiagonalNakano.lean#L43)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.chargeOf_code`](../ANNS/ChapterIII/DiagonalNakano.lean#L51)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_monomial`](../ANNS/ChapterIII/DiagonalNakano.lean#L55)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diag`](../ANNS/ChapterIII/NakanoCountingSlots.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.lineOperator`](../ANNS/ChapterIII/NakanoCountingSlots.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.lineOperator_apply`](../ANNS/ChapterIII/NakanoCountingSlots.lean#L36)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diag_row`](../ANNS/ChapterIII/NakanoCountingSlots.lean#L41)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.omega_diag`](../ANNS/ChapterIII/NakanoCountingSlots.lean#L48)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.lineOperator_diag`](../ANNS/ChapterIII/NakanoCountingSlots.lean#L60)

</details>

## III.2.(184) · The sum of the smallest curvature eigenvalues and the inverse bound

[正則最高次数における最小固有値和と逆作用素の評価 · p. 462](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=480)

On line-bundle-valued (n,q)-forms the sum of the q smallest eigenvalues gives a lower bound for the curvature operator. For positive curvature and 1 ≤ q ≤ n, its reciprocal bounds the inverse quadratic form from above on unit vectors.

(n,q) 型で q 個の最小固有値和を下界とする。正曲率かつ 1 ≤ q ≤ n のとき逆作用素の二次形式も評価。

<details>
<summary>21 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_184`](../ANNS/ChapterIII/SharpLineInverse.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_lower`](../ANNS/ChapterIII/SharpLineLower.lean#L69)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_bounds`](../ANNS/ChapterIII/SharpLineLower.lean#L81)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_positive`](../ANNS/ChapterIII/SharpLineLower.lean#L86)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gammaSum`](../ANNS/ChapterIII/CurvatureSum.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.continuous_gammaSum`](../ANNS/ChapterIII/CurvatureSum.lean#L60)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.firstSum_le`](../ANNS/ChapterIII/SmallestEigenSum.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.bounds_inverse`](../ANNS/ChapterIII/CurvatureInverseBound.lean#L71)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.positive_iff_displays`](../ANNS/ChapterIII/SharpLineLower.lean#L60)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gammaSum_positive`](../ANNS/ChapterIII/CurvatureSum.lean#L64)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gammaSum_chart`](../ANNS/ChapterIII/CurvatureSum.lean#L68)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.displayed_lower`](../ANNS/ChapterIII/CurvatureSum.lean#L76)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.firstSum`](../ANNS/ChapterIII/SmallestEigenSum.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.headIndex`](../ANNS/ChapterIII/SmallestEigenSum.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.head_selected`](../ANNS/ChapterIII/SmallestEigenSum.lean#L35)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.index_le`](../ANNS/ChapterIII/SmallestEigenSum.lean#L38)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.firstSum_pos`](../ANNS/ChapterIII/SmallestEigenSum.lean#L52)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_read`](../ANNS/ChapterIII/DiagonalGramEstimate.lean#L31)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_lower`](../ANNS/ChapterIII/DiagonalGramEstimate.lean#L39)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.top_diagonal_lower`](../ANNS/ChapterIII/DiagonalGramEstimate.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.bounds_fibre`](../ANNS/ChapterIII/CurvatureInverseBound.lean#L65)

</details>

## III.2.(185) · The squared-norm density of (n,q)-forms with values in a bundle of arbitrary rank

[一般階数の (n,q) 形式のノルム密度 · p. 462](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=480)

Increasing the base metric can only decrease the density, with equality for q = 0. The expansion keeps the bundle frame fixed and divides each term by a product of q relative eigenvalues.

底計量に関する単調減少と q = 0 の等号。束の枠を固定したまま q 個の固有値の積で展開。

<details>
<summary>50 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185`](../ANNS/ChapterIII/TopDegreeNormDensity.lean#L74)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185_eq`](../ANNS/ChapterIII/TopDegreeNormDensity.lean#L80)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.formula_185_expansion`](../ANNS/ChapterIII/TopNormComparison.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185_point`](../ANNS/ChapterIII/PointDensityComparison.lean#L88)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.formula_185_array`](../ANNS/ChapterIII/TopNormComparison.lean#L36)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.formula_185_zero`](../ANNS/ChapterIII/TopNormComparison.lean#L46)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_density`](../ANNS/ChapterIII/DiagonalBundleDensity.lean#L43)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_decrease`](../ANNS/ChapterIII/DiagonalBundleDensity.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.center_point`](../ANNS/ChapterIII/TopDegreeNormDensity.lean#L65)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.ratio_real_le`](../ANNS/ChapterIII/PointDensityComparison.lean#L66)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.atCenter`](../ANNS/ChapterIII/PointDensityComparison.lean#L73)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.center_base`](../ANNS/ChapterIII/PointDensityComparison.lean#L77)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.degree_center`](../ANNS/ChapterIII/PointDensityComparison.lean#L83)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.scale_word`](../ANNS/ChapterIII/DiagonalPullWords.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diag_basis`](../ANNS/ChapterIII/DiagonalPullWords.lean#L37)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diag_conj_basis`](../ANNS/ChapterIII/DiagonalPullWords.lean#L42)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.factors`](../ANNS/ChapterIII/DiagonalPullWords.lean#L51)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_word`](../ANNS/ChapterIII/DiagonalPullWords.lean#L53)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_blade`](../ANNS/ChapterIII/DiagonalPullWords.lean#L61)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.densityMap`](../ANNS/ChapterIII/DensityRieszMaps.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dualMap`](../ANNS/ChapterIII/DensityRieszMaps.lean#L38)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.densityMap_apply`](../ANNS/ChapterIII/DensityRieszMaps.lean#L41)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.densityMap_type`](../ANNS/ChapterIII/DensityRieszMaps.lean#L44)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.densityMap_one`](../ANNS/ChapterIII/DensityRieszMaps.lean#L47)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dualMap_apply`](../ANNS/ChapterIII/DensityRieszMaps.lean#L50)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dualMap_type`](../ANNS/ChapterIII/DensityRieszMaps.lean#L53)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dualMap_one`](../ANNS/ChapterIII/DensityRieszMaps.lean#L56)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.density_dual`](../ANNS/ChapterIII/DensityRieszMaps.lean#L59)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_density`](../ANNS/ChapterIII/DensityRieszMaps.lean#L65)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.density_gram`](../ANNS/ChapterIII/DensityRieszMaps.lean#L71)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_gram`](../ANNS/ChapterIII/DensityRieszMaps.lean#L76)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_top`](../ANNS/ChapterIII/DensityRieszMaps.lean#L80)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.antiFactor`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.antiFactor_code`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L36)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.antiFactor_ge`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L43)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diag_posDef`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L47)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.diag_transpose`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L50)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_diagonal_blade`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L53)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_diagonal_read`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L61)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.antiFactor_pos`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L80)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.density_diagonal_read`](../ANNS/ChapterIII/DiagonalDualBasis.lean#L83)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.Coframe.ge_one`](../ANNS/ChapterIII/MetricComparisonFrame.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.Coframe.ratio`](../ANNS/ChapterIII/MetricComparisonFrame.lean#L44)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.backCoeff`](../ANNS/ChapterIII/MetricComparisonFrame.lean#L48)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.fiber_pull`](../ANNS/ChapterIII/MetricComparisonFrame.lean#L50)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.Coframe.normal_fiber`](../ANNS/ChapterIII/MetricComparisonFrame.lean#L55)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.Coframe.diagonal_fiber`](../ANNS/ChapterIII/MetricComparisonFrame.lean#L60)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.pull_unit`](../ANNS/ChapterIII/DiagonalBundleDensity.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.slotNorm`](../ANNS/ChapterIII/DiagonalBundleDensity.lean#L35)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.density_expand`](../ANNS/ChapterIII/DiagonalBundleDensity.lean#L38)

</details>

## III.2.(186) · Inverse curvature density for a positive line bundle

[正曲率の直線束での逆曲率密度 · p. 462](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=480)

For (n,q)-forms with q ≥ 1, increasing the base metric can only decrease the inverse curvature density. The curvature and the two base metrics need not admit simultaneous diagonalization. For q = 1 any two base metrics give equal densities, even without an ordering.

曲率と二つの底計量が同時対角化できない場合も含む。q = 1 の等号では計量の大小関係も不要。

<details>
<summary>42 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186`](../ANNS/ChapterIII/PointInverseDensity.lean#L91)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186_eq`](../ANNS/ChapterIII/PointInverseDensity.lean#L101)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverseEnergy`](../ANNS/ChapterIII/PointInverseDensity.lean#L79)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.inverse_comparison`](../ANNS/ChapterIII/InverseDensityComparison.lean#L45)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.inverse_equality`](../ANNS/ChapterIII/InverseDensityComparison.lean#L57)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverse_pair_decreases`](../ANNS/ChapterIII/PointInverseEnergy.lean#L72)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverse_pair_equal`](../ANNS/ChapterIII/PointInverseEnergy.lean#L83)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.variational_bound`](../ANNS/ChapterIII/LineEnergyPolarization.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.positive_top_succ`](../ANNS/ChapterIII/PointInverseDensity.lean#L61)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverse_test`](../ANNS/ChapterIII/PointInverseDensity.lean#L82)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.Coframe.old_equation`](../ANNS/ChapterIII/InverseDensityComparison.lean#L35)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.Coframe.new_equation`](../ANNS/ChapterIII/InverseDensityComparison.lean#L40)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.line_dual`](../ANNS/ChapterIII/DensityDualNakano.lean#L44)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.eh_lower_top`](../ANNS/ChapterIII/DensityDualNakano.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.line_unit_top`](../ANNS/ChapterIII/DensityDualNakano.lean#L52)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.line_one_unchanged`](../ANNS/ChapterIII/DensityDualNakano.lean#L58)
- [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.central_equation`](../ANNS/ChapterIII/PointInverseEnergy.lean#L61)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.ca_type`](../ANNS/ChapterIII/HighestDegreeSlots.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.eh_top`](../ANNS/ChapterIII/HighestDegreeSlots.lean#L55)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.eh_ea`](../ANNS/ChapterIII/HighestDegreeSlots.lean#L70)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.referenceLower`](../ANNS/ChapterIII/DensityDualLefschetz.lean#L34)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.reference_adjoint`](../ANNS/ChapterIII/DensityDualLefschetz.lean#L37)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.lower_dual`](../ANNS/ChapterIII/DensityDualLefschetz.lean#L45)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.eh_reference_top`](../ANNS/ChapterIII/DensityDualLefschetz.lean#L53)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.curvature_row`](../ANNS/ChapterIII/HighestDegreeWedge.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.curvature_wedge`](../ANNS/ChapterIII/HighestDegreeWedge.lean#L42)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.wedge_top`](../ANNS/ChapterIII/HighestDegreeWedge.lean#L47)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_eh`](../ANNS/ChapterIII/HighestDegreeWedge.lean#L50)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.contracted`](../ANNS/ChapterIII/ContractedEnergy.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.slotEnergy`](../ANNS/ChapterIII/ContractedEnergy.lean#L36)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.slotEnergy_nonneg`](../ANNS/ChapterIII/ContractedEnergy.lean#L39)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_energy`](../ANNS/ChapterIII/ContractedEnergy.lean#L43)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.unit_energy`](../ANNS/ChapterIII/ContractedEnergy.lean#L58)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.energy_nonneg`](../ANNS/ChapterIII/ContractedEnergy.lean#L65)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.energy_increases`](../ANNS/ChapterIII/ContractedEnergy.lean#L70)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.line_pair`](../ANNS/ChapterIII/LineEnergyPolarization.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.line_pair_symm`](../ANNS/ChapterIII/LineEnergyPolarization.lean#L39)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.gram_sub`](../ANNS/ChapterIII/LineEnergyPolarization.lean#L48)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.gram_sub'`](../ANNS/ChapterIII/LineEnergyPolarization.lean#L51)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.typed_sub`](../ANNS/ChapterIII/LineEnergyPolarization.lean#L54)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.inverse_diagonal`](../ANNS/ChapterIII/InverseDensityDiagonal.lean#L33)
- [`ANNS.ChapterIII.Bidegree.FiberHodge.inverse_diagonal_eq`](../ANNS/ChapterIII/InverseDensityDiagonal.lean#L49)

</details>

## III.2.(395) · The Fubini–Study curvature matrix and a lower bound

[Fubini–Study 曲率の成分表示と下界 · p. 900](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=918)

The complex Hessian of ϕ = log(1+|z|²) gives the lower bound |ξ|²/(1+|z|²)² for the Hermitian form of iΘ and the normalization (i/2π)Θ = ddᶜϕ.

ϕ = log(1+|z|²) の複素 Hessian を計算。iΘ の Hermite 形式を |ξ|²/(1+|z|²)² で下から評価し、(i/2π)Θ = ddᶜϕ と照合した。

<details>
<summary>15 Lean declarations / 宣言</summary>

- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.formula_395`](../ANNS/ChapterIII/QuotientCurvature.lean#L51)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.normalized_ddc`](../ANNS/ChapterIII/QuotientCurvature.lean#L70)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.weight`](../ANNS/ChapterIII/QuotientCurvature.lean#L43)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.iTheta`](../ANNS/ChapterIII/QuotientCurvature.lean#L48)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.positive`](../ANNS/ChapterIII/QuotientCurvature.lean#L56)
- [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.normalized`](../ANNS/ChapterIII/QuotientCurvature.lean#L61)
- [`ANNS.ChapterIII.FubiniStudy.fs_entry`](../ANNS/ChapterIII/CurvatureMatrix.lean#L29)
- [`ANNS.ChapterIII.FubiniStudy.fs_h`](../ANNS/ChapterIII/CurvatureMatrix.lean#L55)
- [`ANNS.ChapterIII.FubiniStudy.rank_one`](../ANNS/ChapterIII/CurvatureMatrix.lean#L35)
- [`ANNS.ChapterIII.FubiniStudy.rank_one_product`](../ANNS/ChapterIII/CurvatureMatrix.lean#L43)
- [`ANNS.ChapterIII.FubiniStudy.lower_estimate`](../ANNS/ChapterIII/CurvaturePositive.lean#L27)
- [`ANNS.ChapterIII.FubiniStudy.fs_hermitian`](../ANNS/ChapterIII/CurvaturePositive.lean#L40)
- [`ANNS.ChapterIII.FubiniStudy.fs_posDef`](../ANNS/ChapterIII/CurvaturePositive.lean#L47)
- [`ANNS.ChapterIII.FubiniStudy.fs_pos`](../ANNS/ChapterIII/CurvaturePositive.lean#L36)
- [`ANNS.ChapterIII.FubiniStudy.fs_positive`](../ANNS/ChapterIII/CurvaturePositive.lean#L58)

</details>
