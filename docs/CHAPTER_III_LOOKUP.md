# Chapter III　番号別早見表

番号から証明の範囲へ、宣言名から Lean の該当行へ移動できます。列の数字は印刷ページです。
演習には Appendix の解答開始ページを載せています。定義・記号には「定義」を付けました。
各行に一つの宣言を示しています。関連する主要な宣言は `python3 scripts/lookup.py III.1.41 --lean` のように検索できます。

[使い方と適用範囲](CHAPTER_III.ja.md) ・ [全章の索引](THEOREM_INDEX.md)

[English](CHAPTER_III_LOOKUP.en.md)

III.1.1–45 と III.2.1–121、123–126、157、162–165、169、174 を収録しています。III.1.37 は式 (135) など数学的内容に限ります。
「仮定付き」の III.2.55 は[実解析的三角形分割](ASSUMPTIONS.md#real-analytic-triangulation)、III.2.57 は[局所主化](ASSUMPTIONS.md#local-principal-resolution)の存在を仮定します。III.2.71 は[局所主化の構成](ASSUMPTIONS.md#local-principalization)、III.2.72 は[局所有限な解消の塔](ASSUMPTIONS.md#desingularization-tower)を仮定します。III.2.71 の仮定から III.2.57 に必要な分解も得られます。III.2.88 の逆向きは、被約化の特異点での[正則円板による判定](ASSUMPTIONS.md#singular-disk-criterion)を仮定します。III.2.96・98・99・103 では一般の積分カレントの存在に III.2.72 を使います。III.2.103 は[有理数しきい値での解析性](ASSUMPTIONS.md#siu-rational-levels)、III.2.113 は[大域正則化](ASSUMPTIONS.md#global-regularization)を仮定します。III.2.56 は三角形分割が与えられた場合を扱います。
[式 (120)–(135)、(138)–(186)、(395) と本文5か所の補足表](CHAPTER_III_SUPPLEMENT.md) も参照できます。

## §1

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [III.1.1](THEOREM_INDEX.md#iii-1-1) | 複素化した接空間と二つの固有空間 | 333 | — | [`ANNS.ChapterIII.ComplexTangent.remark_1_1`](../ANNS/ChapterIII/ComplexFrame.lean#L44) |
| [III.1.2](THEOREM_INDEX.md#iii-1-2) | 形式から誘導されるカレントと複素共役 | 334 | 890 | [`ANNS.ChapterIII.FormConjugation.mini_exercise_1_2`](../ANNS/ChapterIII/ConjugateWedge.lean#L52) |
| [III.1.3](THEOREM_INDEX.md#iii-1-3) | 実 (1,1) 形式、Hermite 計量と実計量 | 336 | — | [`ANNS.ChapterIII.OneOne.formula_95`](../ANNS/ChapterIII/FundamentalForm.lean#L28) |
| [III.1.4](THEOREM_INDEX.md#iii-1-4) | 実座標での計量と複素構造 | 337 | 890 | [`ANNS.ChapterIII.OneOne.mini_exercise_1_4`](../ANNS/ChapterIII/FundamentalForm.lean#L87) |
| [III.1.5](THEOREM_INDEX.md#iii-1-5) | 定義　半正値の (p,p) 形式とカレント | 337 | — | [`ANNS.ChapterIII.Bidegree.SemipositiveAt`](../ANNS/ChapterIII/TestWedge.lean#L55) |
| [III.1.6](THEOREM_INDEX.md#iii-1-6) | 強半正値性と弱半正値性の両端次数 | 337 | — | [`ANNS.ChapterIII.Bidegree.remark_1_6_one`](../ANNS/ChapterIII/StrongPositive.lean#L82) |
| [III.1.7](THEOREM_INDEX.md#iii-1-7) | 半正値性のアフィン引き戻し判定 | 338 | — | [`ANNS.ChapterIII.Bidegree.lemma_1_7_coordinates`](../ANNS/ChapterIII/WeakPositive.lean#L35) |
| [III.1.8](THEOREM_INDEX.md#iii-1-8) | ユニタリなアフィン座標による標準形 | 339 | — | [`ANNS.ChapterIII.NormalCoordinates.formula_96`](../ANNS/ChapterIII/NormalPullback.lean#L40) |
| [III.1.9](THEOREM_INDEX.md#iii-1-9) | 外微分の消滅と二次座標による一次項の消去 | 340 | — | [`ANNS.ChapterIII.NormalCoordinates.lemma_1_9_pullback`](../ANNS/ChapterIII/NormalPullback.lean#L58) |
| [III.1.10](THEOREM_INDEX.md#iii-1-10) | ∂ と ∂̄ の二乗、混合項の反交換 | 342 | 892 | [`ANNS.ChapterIII.Bidegree.mini_exercise_1_10`](../ANNS/ChapterIII/Dolbeault.lean#L60) |
| [III.1.11](THEOREM_INDEX.md#iii-1-11) | 複素 Hessian のトレース、dᶜ と調和性 | 343 | — | [`ANNS.ChapterIII.Levi.remark_1_11`](../ANNS/ChapterIII/HessianTrace.lean#L69) |
| [III.1.12](THEOREM_INDEX.md#iii-1-12) | 定義関数の商・複素接空間・Levi 形式の変換 | 345 | 893 | [`ANNS.ChapterIII.Hypersurface.mini_exercise_1_12_iv`](../ANNS/ChapterIII/LeviInertia.lean#L52) |
| [III.1.13](THEOREM_INDEX.md#iii-1-13) | 側を選ばない場合の階数と符号反転 | 346 | — | [`ANNS.ChapterIII.Hypersurface.remark_1_13`](../ANNS/ChapterIII/LeviInertia.lean#L68) |
| [III.1.14](THEOREM_INDEX.md#iii-1-14) | 実超曲面の二次正規形と余項 | 346 | — | [`ANNS.ChapterIII.Hypersurface.lemma_1_14`](../ANNS/ChapterIII/HypersurfaceNormal.lean#L48) |
| [III.1.15](THEOREM_INDEX.md#iii-1-15) | 一変数の曲線の正規形 | 351 | — | [`ANNS.ChapterIII.Hypersurface.remark_1_15`](../ANNS/ChapterIII/CurveNormal.lean#L42) |
| [III.1.16](THEOREM_INDEX.md#iii-1-16) | dᶜ・外微分・Lie 括弧と Levi 平坦性 | 351 | 895 | [`ANNS.ChapterIII.Hypersurface.mini_exercise_1_16_iv`](../ANNS/ChapterIII/LeviFlat.lean#L64) |
| [III.1.17](THEOREM_INDEX.md#iii-1-17) | 複素一次元の Levi 平坦性と一点の葉 | 352 | — | [`ANNS.ChapterIII.Hypersurface.remark_1_17`](../ANNS/ChapterIII/CurveTangent.lean#L40) |
| [III.1.18](THEOREM_INDEX.md#iii-1-18) | 各変数正則性・級数表示・古典および弱 Cauchy–Riemann 方程式 | 353 | — | [`ANNS.ChapterIII.theorem_1_18`](../ANNS/ChapterIII/HartogsWeak.lean#L66) |
| [III.1.19](THEOREM_INDEX.md#iii-1-19) | 弱解の正則代表元の存在と一意性 | 353 | — | [`ANNS.ChapterIII.remark_1_19`](../ANNS/ChapterIII/HartogsWeak.lean#L46) |
| [III.1.20](THEOREM_INDEX.md#iii-1-20) | 各変数の正則性からの同時正則性 | 354 | — | [`ANNS.ChapterIII.Hartogs.Separate.analytic`](../ANNS/ChapterIII/HartogsSeparate.lean#L22) |
| [III.1.21](THEOREM_INDEX.md#iii-1-21) | 各スライスの Taylor 係数が正則であること | 358 | 897 | [`ANNS.ChapterIII.Hartogs.mini_exercise_1_21`](../ANNS/ChapterIII/HartogsInduction.lean#L34) |
| [III.1.22](THEOREM_INDEX.md#iii-1-22) | 任意次元での Hartogs の定理 | 358 | — | [`ANNS.ChapterIII.Hartogs.Separate.analytic`](../ANNS/ChapterIII/HartogsSeparate.lean#L22) |
| [III.1.23](THEOREM_INDEX.md#iii-1-23) | 多重円板上での多重級数と指定変数での展開 | 358 | — | [`ANNS.ChapterIII.PowerSeries.remark_1_23_separate`](../ANNS/ChapterIII/HartogsExpansion.lean#L58) |
| [III.1.24](THEOREM_INDEX.md#iii-1-24) | 選んだ変数での球面ノルムと一変数の Taylor 剰余 | 361 | — | [`ANNS.ChapterIII.Hardy.remark_1_24`](../ANNS/ChapterIII/HardyDiscNorm.lean#L22) |
| [III.1.25](THEOREM_INDEX.md#iii-1-25) | 正規座標の存在と Riemann 体積 | 376 | — | [`ANNS.ChapterIII.NormalCoordinates.remark_1_25`](../ANNS/ChapterIII/HolomorphicCoordinates.lean#L50) |
| [III.1.26](THEOREM_INDEX.md#iii-1-26) | 定義　最後の変数についての位数と Weierstrass 多項式 | 377 | — | [`ANNS.ChapterIII.Weierstrass.Regular`](../ANNS/ChapterIII/RegularOrder.lean#L79) |
| [III.1.27](THEOREM_INDEX.md#iii-1-27) | 球面境界値と正則関数による完備化の表示 | 377 | — | [`ANNS.ChapterIII.Hardy.remark_1_27`](../ANNS/ChapterIII/HardyIdentification.lean#L100) |
| [III.1.28](THEOREM_INDEX.md#iii-1-28) | Weierstrass の除法 | 379 | — | [`ANNS.ChapterIII.Weierstrass.theorem_1_28`](../ANNS/ChapterIII/WeierstrassDivision.lean#L80) |
| [III.1.29](THEOREM_INDEX.md#iii-1-29) | Weierstrass の準備定理 | 380 | — | [`ANNS.ChapterIII.Weierstrass.theorem_1_29`](../ANNS/ChapterIII/Preparation.lean#L72) |
| [III.1.30](THEOREM_INDEX.md#iii-1-30) | 正則な方向への線形座標変換と局所環 | 381 | — | [`ANNS.ChapterIII.Weierstrass.lemma_1_30`](../ANNS/ChapterIII/RegularCoordinates.lean#L38) |
| [III.1.31](THEOREM_INDEX.md#iii-1-31) | 多項式と正則関数芽の商の同型、有限自由基底 | 382 | — | [`ANNS.ChapterIII.Weierstrass.proposition_1_31_algebra`](../ANNS/ChapterIII/WeierstrassQuotient.lean#L84) |
| [III.1.32](THEOREM_INDEX.md#iii-1-32) | 構造層の茎の Noether 性 | 382 | — | [`ANNS.ChapterIII.theorem_1_32`](../ANNS/ChapterIII/StalkAlgebra.lean#L45) |
| [III.1.33](THEOREM_INDEX.md#iii-1-33) | 構造層の茎の一意分解性 | 383 | — | [`ANNS.ChapterIII.theorem_1_33`](../ANNS/ChapterIII/StalkAlgebra.lean#L50) |
| [III.1.34](THEOREM_INDEX.md#iii-1-34) | 商の Noether 性と二重点の例 | 384 | — | [`ANNS.ChapterIII.remark_1_34`](../ANNS/ChapterIII/StalkAlgebra.lean#L66) |
| [III.1.35](THEOREM_INDEX.md#iii-1-35) | 定義　環の層と関係層 | 384 | — | [`ANNS.ChapterIII.Coherence.Relations`](../ANNS/ChapterIII/Relations.lean#L61) |
| [III.1.36](THEOREM_INDEX.md#iii-1-36) | 定義　局所有限生成と連接性 | 384 | — | [`ANNS.ChapterIII.definition_1_36`](../ANNS/ChapterIII/CoherentDefinition.lean#L85) |
| [III.1.37](THEOREM_INDEX.md#iii-1-37) | 数学的内容　近傍で共通の生成元と式 (135) | 384 | — | [`ANNS.ChapterIII.remark_1_37`](../ANNS/ChapterIII/GenerationEpi.lean#L93) |
| [III.1.38](THEOREM_INDEX.md#iii-1-38) | 連接でない二つの消滅イデアル層 | 386 | — | [`ANNS.ChapterIII.example_1_38`](../ANNS/ChapterIII/NoncoherentIdeals.lean#L67) |
| [III.1.39](THEOREM_INDEX.md#iii-1-39) | 連接層の三項補題 | 387 | — | [`ANNS.ChapterIII.proposition_1_39`](../ANNS/ChapterIII/ThreeLemma.lean#L69) |
| [III.1.40](THEOREM_INDEX.md#iii-1-40) | 正方とは限らない行列の核 | 387 | — | [`ANNS.ChapterIII.lemma_1_40`](../ANNS/ChapterIII/MatrixKernel.lean#L96) |
| [III.1.41](THEOREM_INDEX.md#iii-1-41) | 岡の第一連接定理 | 388 | — | [`ANNS.ChapterIII.theorem_1_41`](../ANNS/ChapterIII/OkaFirst.lean#L27) |
| [III.1.42](THEOREM_INDEX.md#iii-1-42) | 積近傍全体での有界次数の多項式関係 | 388 | — | [`ANNS.ChapterIII.lemma_1_42`](../ANNS/ChapterIII/PolynomialRelations.lean#L108) |
| [III.1.43](THEOREM_INDEX.md#iii-1-43) | 局所有限生成部分層とイデアル層 | 392 | — | [`ANNS.ChapterIII.proposition_1_43`](../ANNS/ChapterIII/AnalyticIdeals.lean#L37) |
| [III.1.44](THEOREM_INDEX.md#iii-1-44) | 強 Noether 性 | 392 | — | [`ANNS.ChapterIII.theorem_1_44`](../ANNS/ChapterIII/StrongNoetherian.lean#L67) |
| [III.1.45](THEOREM_INDEX.md#iii-1-45) | 任意の大域切断族の生成イデアル | 395 | — | [`ANNS.ChapterIII.corollary_1_45`](../ANNS/ChapterIII/GeneratedIdeal.lean#L102) |

## §2

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [III.2.1](THEOREM_INDEX.md#iii-2-1) | 定義　複素多様体と局所環付き空間 | 396 | — | [`ANNS.ChapterIII.ComplexGeometry.definition_2_1`](../ANNS/ChapterIII/ComplexManifold.lean#L42) |
| [III.2.2](THEOREM_INDEX.md#iii-2-2) | 定義　正則写像・双正則写像と構造層の射 | 397 | — | [`ANNS.ChapterIII.ComplexGeometry.Modeled.mapEquiv`](../ANNS/ChapterIII/ManifoldMaps.lean#L47) |
| [III.2.3](THEOREM_INDEX.md#iii-2-3) | 開部分・被覆・射影空間・有限積・ファイバー束 | 398 | — | [`ANNS.ChapterIII.ComplexGeometry.example_2_3_open`](../ANNS/ChapterIII/ComplexOpen.lean#L66) |
| [III.2.4](THEOREM_INDEX.md#iii-2-4) | Riemann 面・複素曲線・複素曲面 | 399 | — | [`ANNS.ChapterIII.ComplexGeometry.riemann_sphere`](../ANNS/ChapterIII/RiemannSurfaces.lean#L62) |
| [III.2.5](THEOREM_INDEX.md#iii-2-5) | 構造層の連接性と局所環の Noether 性・一意分解 | 399 | — | [`ANNS.ChapterIII.ComplexGeometry.corollary_2_5`](../ANNS/ChapterIII/ManifoldLocalRings.lean#L58) |
| [III.2.6](THEOREM_INDEX.md#iii-2-6) | Hermite 計量、基本形式、Kähler 正規座標 | 401 | — | [`ANNS.ChapterIII.ComplexGeometry.Fundamental.remark_2_6`](../ANNS/ChapterIII/GlobalFundamental.lean#L78) |
| [III.2.7](THEOREM_INDEX.md#iii-2-7) | 定義　複素部分多様体と独立な正則方程式 | 401 | — | [`ANNS.ChapterIII.ComplexGeometry.definition_2_7`](../ANNS/ChapterIII/IndependentEquations.lean#L63) |
| [III.2.8](THEOREM_INDEX.md#iii-2-8) | 部分多様体の消滅イデアルの連接性と商層の逆像 | 401 | 898 | [`ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_i`](../ANNS/ChapterIII/SliceAnalytic.lean#L74) |
| [III.2.9](THEOREM_INDEX.md#iii-2-9) | 定義　正則はめ込み・埋め込み・固有埋め込みの像 | 402 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_9`](../ANNS/ChapterIII/ImmersionTests.lean#L47) |
| [III.2.10](THEOREM_INDEX.md#iii-2-10) | Levi 葉の正則座標と包含の正則はめ込み性 | 402 | 898 | [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.mini_exercise_2_10_iii`](../ANNS/ChapterIII/LeafAtlas.lean#L66) |
| [III.2.11](THEOREM_INDEX.md#iii-2-11) | 定義　正則ベクトル束、局所枠と式 (142) | 403 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.definition_2_11`](../ANNS/ChapterIII/HolomorphicBundle.lean#L79) |
| [III.2.12](THEOREM_INDEX.md#iii-2-12) | 正則切断の層による同型類の分類と式 (143) | 404 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.theorem_2_12`](../ANNS/ChapterIII/BundleClassification.lean#L68) |
| [III.2.13](THEOREM_INDEX.md#iii-2-13) | 階数の跳び、層の核・像・余核と Hom 束 | 405 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.remark_2_13`](../ANNS/ChapterIII/RankJump.lean#L79) |
| [III.2.14](THEOREM_INDEX.md#iii-2-14) | 積束、接束と余接束、射影空間上のトートロジカル直線束 | 406 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.example_2_14_trivial`](../ANNS/ChapterIII/TrivialBundleFree.lean#L59) |
| [III.2.15](THEOREM_INDEX.md#iii-2-15) | 複素多様体の一点ブローアップと例外超曲面 | 407 | — | [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.remark_2_15`](../ANNS/ChapterIII/ManifoldBlowup.lean#L36) |
| [III.2.16](THEOREM_INDEX.md#iii-2-16) | 有限局所自由層とその射の核・像・余核の連接性 | 407 | — | [`ANNS.ChapterIII.ComplexGeometry.corollary_2_16`](../ANNS/ChapterIII/BundleCoherence.lean#L30) |
| [III.2.17](THEOREM_INDEX.md#iii-2-17) | 束値形式の ∂̄、一般の枠で d が定まらない例、正則形式の層 | 409 | 899 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.mini_exercise_2_17_i`](../ANNS/ChapterIII/BundleDolbeault.lean#L73) |
| [III.2.18](THEOREM_INDEX.md#iii-2-18) | 層とベクトル束の記法、点の極大イデアル、射影空間の捻り | 409 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.maximalIdealEquiv`](../ANNS/ChapterIII/PointIdealEquiv.lean#L53) |
| [III.2.19](THEOREM_INDEX.md#iii-2-19) | 定義　接続の定義と切断から任意次数の束値形式への延長 | 411 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.definition_2_19`](../ANNS/ChapterIII/ConnectionEquivalence.lean#L85) |
| [III.2.20](THEOREM_INDEX.md#iii-2-20) | Chern 接続の存在と一意性、計量適合性と (0,1) 部分 | 412 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_20`](../ANNS/ChapterIII/ChernConnection.lean#L81) |
| [III.2.21](THEOREM_INDEX.md#iii-2-21) | 直線束の二つの計量の比と曲率類の計量独立性 | 413 | 900 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mini_2_21`](../ANNS/ChapterIII/LineIndependence.lean#L63) |
| [III.2.22](THEOREM_INDEX.md#iii-2-22) | 第一 Chern 類と実曲率形式の比較、計量独立性、正則引き戻し | 413 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22`](../ANNS/ChapterIII/ChernRepresentative.lean#L71) |
| [III.2.23](THEOREM_INDEX.md#iii-2-23) | 射影直線・複素平面・単位円板の三つの接束計量 | 414 | — | [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.example_2_23_i`](../ANNS/ChapterIII/ProjectiveMass.lean#L58) |
| [III.2.24](THEOREM_INDEX.md#iii-2-24) | 曲率と基本形式が定数倍になる場合とならない場合 | 414 | — | [`ANNS.ChapterIII.FubiniStudy.remark_2_24`](../ANNS/ChapterIII/ThreeCoefficients.lean#L65) |
| [III.2.25](THEOREM_INDEX.md#iii-2-25) | 射影直線の接束・普遍直線束の符号と整数次数 | 415 | — | [`ANNS.ChapterIII.ComplexGeometry.LineDegree.remark_2_25`](../ANNS/ChapterIII/DegreeSummary.lean#L46) |
| [III.2.26](THEOREM_INDEX.md#iii-2-26) | 商直線の Fubini–Study 計量と曲率の正値性 | 415 | 900 | [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.mini_2_26`](../ANNS/ChapterIII/FubiniStudyMetric.lean#L58) |
| [III.2.27](THEOREM_INDEX.md#iii-2-27) | 定義　解析的部分集合と消滅イデアルの茎 | 415 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_27`](../ANNS/ChapterIII/AnalyticZeroSet.lean#L40) |
| [III.2.28](THEOREM_INDEX.md#iii-2-28) | 定義　閉解析的部分空間の台・構造層・包含射 | 416 | — | [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.definition_2_28`](../ANNS/ChapterIII/ClosedSubspace.lean#L49) |
| [III.2.29](THEOREM_INDEX.md#iii-2-29) | 定義　複素空間・特異点・被約性 | 416 | — | [`ANNS.ChapterIII.ComplexGeometry.definition_2_29`](../ANNS/ChapterIII/ComplexSpace.lean#L44) |
| [III.2.30](THEOREM_INDEX.md#iii-2-30) | 解析的な位相の局所コンパクト性 | 417 | — | [`ANNS.ChapterIII.ComplexGeometry.remark_2_30`](../ANNS/ChapterIII/ComplexLocalCompact.lean#L38) |
| [III.2.31](THEOREM_INDEX.md#iii-2-31) | 複素多様体・一点と二重点・二直線の交差 | 417 | — | [`ANNS.ChapterIII.ComplexGeometry.example_2_31_i`](../ANNS/ChapterIII/ComplexModels.lean#L26) |
| [III.2.32](THEOREM_INDEX.md#iii-2-32) | 解析的でない二つの閉集合 | 418 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.example_2_32`](../ANNS/ChapterIII/NonanalyticExamples.lean#L60) |
| [III.2.33](THEOREM_INDEX.md#iii-2-33) | 定義　複素空間の正則写像と商上に誘導される射 | 418 | — | [`ANNS.ChapterIII.ComplexGeometry.CpxSp.definition_2_33`](../ANNS/ChapterIII/ComplexSpaceMaps.lean#L38) |
| [III.2.34](THEOREM_INDEX.md#iii-2-34) | 商の射の局所持ち上げと全正則関数芽での等式 | 419 | 900 | [`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.mini_exercise_2_34`](../ANNS/ChapterIII/AmbientRealization.lean#L66) |
| [III.2.35](THEOREM_INDEX.md#iii-2-35) | 定義　複素空間の圏と二重点の自己射 | 419 | — | [`ANNS.ChapterIII.ComplexGeometry.CpxSp.definition_2_35`](../ANNS/ChapterIII/ComplexSpaceMaps.lean#L41) |
| [III.2.36](THEOREM_INDEX.md#iii-2-36) | 構造層の連接性と閉複素部分空間 | 419 | — | [`ANNS.ChapterIII.ComplexGeometry.proposition_2_36`](../ANNS/ChapterIII/ClosedComplexSpace.lean#L54) |
| [III.2.37](THEOREM_INDEX.md#iii-2-37) | リュッケルトの零点定理とイデアル層の根基 | 420 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37`](../ANNS/ChapterIII/AnalyticSetGerms.lean#L68) |
| [III.2.38](THEOREM_INDEX.md#iii-2-38) | 定義　被約化と解析的部分集合の標準構造 | 421 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.definition_2_38`](../ANNS/ChapterIII/ReductionSpace.lean#L66) |
| [III.2.39](THEOREM_INDEX.md#iii-2-39) | 定義　既約性と局所分枝の有限分解 | 422 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.definition_2_39`](../ANNS/ChapterIII/IrreducibleSpace.lean#L67) |
| [III.2.40](THEOREM_INDEX.md#iii-2-40) | 定義　局所次元・大域次元と孤立した共通零点 | 422 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.definition_2_40`](../ANNS/ChapterIII/SpaceDimension.lean#L92) |
| [III.2.41](THEOREM_INDEX.md#iii-2-41) | 純次元と連結な非純次元の例 | 423 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.remark_2_41`](../ANNS/ChapterIII/PureDimension.lean#L56) |
| [III.2.42](THEOREM_INDEX.md#iii-2-42) | 分岐被覆と放物線の射影 | 424 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.example_2_42`](../ANNS/ChapterIII/ParabolaProjection.lean#L60) |
| [III.2.43](THEOREM_INDEX.md#iii-2-43) | 局所パラメータ表示定理 | 424 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.theorem_2_43`](../ANNS/ChapterIII/DomainParametrization.lean#L41) |
| [III.2.44](THEOREM_INDEX.md#iii-2-44) | 正則部分の局所連結性と稠密性 | 425 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.corollary_2_44`](../ANNS/ChapterIII/ConnectedRegularLocus.lean#L59) |
| [III.2.45](THEOREM_INDEX.md#iii-2-45) | 大域既約成分と正則部分の連結成分 | 426 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.theorem_2_45`](../ANNS/ChapterIII/IrreducibleComponents.lean#L65) |
| [III.2.46](THEOREM_INDEX.md#iii-2-46) | 既約空間の純次元性と局所枝による判定 | 426 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_46`](../ANNS/ChapterIII/PureByBranches.lean#L67) |
| [III.2.47](THEOREM_INDEX.md#iii-2-47) | 節点三次曲線の大域既約性と二つの局所枝 | 427 | — | [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.example_2_47`](../ANNS/ChapterIII/CubicExample.lean#L42) |
| [III.2.48](THEOREM_INDEX.md#iii-2-48) | 局所次元の上半連続性 | 428 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_48`](../ANNS/ChapterIII/UpperLocalDimension.lean#L83) |
| [III.2.49](THEOREM_INDEX.md#iii-2-49) | 二重直線、座標軸の交差、平面と横断直線の和 | 428 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.example_2_49`](../ANNS/ChapterIII/DimensionIllustrations.lean#L52) |
| [III.2.50](THEOREM_INDEX.md#iii-2-50) | 複素曲線・複素曲面と Riemann 面 | 428 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_50`](../ANNS/ChapterIII/CurvesAndSurfaces.lean#L55) |
| [III.2.51](THEOREM_INDEX.md#iii-2-51) | 定義　余次元・純余次元と複素超曲面 | 429 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.definition_2_51`](../ANNS/ChapterIII/Hypersurfaces.lean#L46) |
| [III.2.52](THEOREM_INDEX.md#iii-2-52) | 特異点集合の解析性とヤコビ行列の階数 | 429 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_52`](../ANNS/ChapterIII/SingularLocus.lean#L71) |
| [III.2.53](THEOREM_INDEX.md#iii-2-53) | フェルマー三次曲線の非特異性 | 430 | — | [`ANNS.ChapterIII.ComplexGeometry.Fermat.example_2_53`](../ANNS/ChapterIII/FermatCubic.lean#L50) |
| [III.2.54](THEOREM_INDEX.md#iii-2-54) | 有限正則写像の次元比較 | 430 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.lemma_2_54`](../ANNS/ChapterIII/FiniteMapDimension.lean#L68) |
| [III.2.55](THEOREM_INDEX.md#iii-2-55) | 仮定付き　実解析的な三角形分割と解析的部分集合の同時細分 | 431 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55`](../ANNS/ChapterIII/AnalyticTriangulation.lean#L67) |
| [III.2.56](THEOREM_INDEX.md#iii-2-56) | 三角形分割からの近傍の強変形収縮と整係数ホモロジー | 431 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_56`](../ANNS/ChapterIII/AnalyticNeighborhood.lean#L43) |
| [III.2.57](THEOREM_INDEX.md#iii-2-57) | 仮定付き　Łojasiewicz の勾配不等式 | 432 | — | [`ANNS.ChapterIII.Gradient.theorem_2_57`](../ANNS/ChapterIII/GradientInequality.lean#L59) |
| [III.2.58](THEOREM_INDEX.md#iii-2-58) | 被約複素空間上の正則ベクトル束と局所自由層 | 432 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.proposition_2_58`](../ANNS/ChapterIII/SpaceBundleClasses.lean#L68) |
| [III.2.59](THEOREM_INDEX.md#iii-2-59) | 定義　Weil 因子、台、有効性と開集合への制限 | 433 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.definition_2_59`](../ANNS/ChapterIII/WeilDivisor.lean#L68) |
| [III.2.60](THEOREM_INDEX.md#iii-2-60) | 複素超曲面の局所方程式と局所枝の素因数分解 | 433 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.proposition_2_60`](../ANNS/ChapterIII/HypersurfaceEquation.lean#L56) |
| [III.2.61](THEOREM_INDEX.md#iii-2-61) | 定義　点での消滅次数、極大イデアルの冪、Taylor 係数の最小全次数 | 434 | — | [`ANNS.ChapterIII.VanishingOrder.definition_2_61`](../ANNS/ChapterIII/PointMultiplicity.lean#L40) |
| [III.2.62](THEOREM_INDEX.md#iii-2-62) | 定義　既約超曲面に沿う次数、各局所枝の重複度と横断変数の指数 | 435 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.definition_2_62`](../ANNS/ChapterIII/HypersurfaceOrder.lean#L54) |
| [III.2.63](THEOREM_INDEX.md#iii-2-63) | 対数型の重みを持つ多重円板・球での局所二乗可積分性 | 435 | 901 | [`ANNS.ChapterIII.WeightedIntegral.mini_exercise_2_63_i`](../ANNS/ChapterIII/WeightedPolydisc.lean#L58) |
| [III.2.64](THEOREM_INDEX.md#iii-2-64) | 定義　有理型関数の層、零因子と主因子、極、開集合上の局所方程式 | 436 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.definition_2_64`](../ANNS/ChapterIII/PrincipalQuotient.lean#L57) |
| [III.2.65](THEOREM_INDEX.md#iii-2-65) | 因子に付随する直線束・標準切断と可逆層 O(D) | 437 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.proposition_2_65`](../ANNS/ChapterIII/DivisorManifold.lean#L68) |
| [III.2.66](THEOREM_INDEX.md#iii-2-66) | 射影直線の一点因子と普遍直線束の双対 | 437 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.example_2_66`](../ANNS/ChapterIII/ProjectivePointLine.lean#L61) |
| [III.2.67](THEOREM_INDEX.md#iii-2-67) | 定義　Cartier 因子の局所方程式と商の層、複素多様体上の Weil 因子との群同型 | 438 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.definition_2_67`](../ANNS/ChapterIII/CartierGluing.lean#L64) |
| [III.2.68](THEOREM_INDEX.md#iii-2-68) | 二次錐の非 Cartier な素 Weil 因子と指数 2 | 438 | — | [`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.example_2_68`](../ANNS/ChapterIII/ConeIndexTwo.lean#L63) |
| [III.2.69](THEOREM_INDEX.md#iii-2-69) | 定義　正規交差・単純正規交差、固有改変と点ブローアップ | 439 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.definition_2_69`](../ANNS/ChapterIII/NormalCrossings.lean#L58) |
| [III.2.70](THEOREM_INDEX.md#iii-2-70) | 定義　Cartier 因子の引き戻し、イデアルの拡大と直線束 | 440 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.definition_2_70`](../ANNS/ChapterIII/DivisorPullExistence.lean#L50) |
| [III.2.71](THEOREM_INDEX.md#iii-2-71) | 仮定付き　連接イデアルのコンパクト集合近傍での対数解消 | 441 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.theorem_2_71`](../ANNS/ChapterIII/PrincipalizationInput.lean#L85) |
| [III.2.72](THEOREM_INDEX.md#iii-2-72) | 仮定付き　被約複素空間の特異点解消とコンパクトな特異集合 | 442 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72`](../ANNS/ChapterIII/DesingularizationInput.lean#L59) |
| [III.2.73](THEOREM_INDEX.md#iii-2-73) | 尖点 y² = x³ の 3 回の点ブローアップ | 442 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.example_2_73`](../ANNS/ChapterIII/CuspResolution.lean#L102) |
| [III.2.74](THEOREM_INDEX.md#iii-2-74) | (x, y²) の主化と根基の主化の違い | 444 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.example_2_74`](../ANNS/ChapterIII/FatPointResolution.lean#L96) |
| [III.2.75](THEOREM_INDEX.md#iii-2-75) | 定義　多重調和関数・反正則関数と座標独立性 | 444 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_75`](../ANNS/ChapterIII/PluriharmonicAtlas.lean#L66) |
| [III.2.76](THEOREM_INDEX.md#iii-2-76) | 調和性と多重調和性を区別する二つの計量 | 444 | — | [`ANNS.ChapterIII.Pluriharmonic.Metrics.example_2_76`](../ANNS/ChapterIII/ConformalComparison.lean#L63) |
| [III.2.77](THEOREM_INDEX.md#iii-2-77) | 連結開近傍での正則実部表示と純虚定数の一意性 | 445 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_77`](../ANNS/ChapterIII/AtlasPluriharmonicSplit.lean#L82) |
| [III.2.78](THEOREM_INDEX.md#iii-2-78) | ∂h の完全性、大域的な正則実部と C* の反例 | 445 | 901 | [`ANNS.ChapterIII.ComplexGeometry.Atlas.exercise_2_78_i`](../ANNS/ChapterIII/AtlasPrimitive.lean#L80) |
| [III.2.79](THEOREM_INDEX.md#iii-2-79) | C* 上の多重調和関数と一意な対数係数 | 446 | 902 | [`ANNS.ChapterIII.Pluriharmonic.Punctured.exercise_2_79`](../ANNS/ChapterIII/PuncturedPlaneDecomposition.lean#L45) |
| [III.2.80](THEOREM_INDEX.md#iii-2-80) | 定義　アフィン複素直線による多重劣調和性 | 446 | — | [`ANNS.ChapterIII.Plurisubharmonic.Psh`](../ANNS/ChapterIII/PshAffineLines.lean#L35) |
| [III.2.81](THEOREM_INDEX.md#iii-2-81) | C² の多重劣調和性、複素 Hessian と (1,1) 形式の半正値性 | 446 | — | [`ANNS.ChapterIII.Plurisubharmonic.proposition_2_81`](../ANNS/ChapterIII/PshHessian.lean#L48) |
| [III.2.82](THEOREM_INDEX.md#iii-2-82) | 局所可積分性、半正値カレントと一意な多重劣調和代表 | 447 | — | [`ANNS.ChapterIII.Plurisubharmonic.Representation.proposition_2_82`](../ANNS/ChapterIII/WeakComparison.lean#L67) |
| [III.2.83](THEOREM_INDEX.md#iii-2-83) | 正則写像による多重劣調和関数の引き戻し | 448 | — | [`ANNS.ChapterIII.Plurisubharmonic.proposition_2_83`](../ANNS/ChapterIII/PshHolomorphicPull.lean#L26) |
| [III.2.84](THEOREM_INDEX.md#iii-2-84) | 微分可能性を仮定しない両符号による多重調和性の判定 | 448 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_84`](../ANNS/ChapterIII/PshAtlasSigns.lean#L36) |
| [III.2.85](THEOREM_INDEX.md#iii-2-85) | 定義　狭義多重劣調和性、コンパクト台をもつ摂動、凸関数との合成と管状領域 | 448 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_85`](../ANNS/ChapterIII/StrictTests.lean#L37) |
| [III.2.86](THEOREM_INDEX.md#iii-2-86) | 多様体上の上包絡の上半連続正則化 | 449 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_86`](../ANNS/ChapterIII/AtlasEnvelope.lean#L63) |
| [III.2.87](THEOREM_INDEX.md#iii-2-87) | 定義　複素空間上の多重劣調和関数と同時延長 | 450 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87`](../ANNS/ChapterIII/PshDefinition.lean#L45) |
| [III.2.88](THEOREM_INDEX.md#iii-2-88) | 仮定付き　Fornæss–Narasimhan の円板判定 | 450 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.theorem_2_88`](../ANNS/ChapterIII/DiskCriterionSingular.lean#L71) |
| [III.2.89](THEOREM_INDEX.md#iii-2-89) | 正則切断の絶対値自乗和の対数 | 451 | 902 | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89`](../ANNS/ChapterIII/LogSectionPotentials.lean#L68) |
| [III.2.90](THEOREM_INDEX.md#iii-2-90) | 複素空間の局所最大値原理 | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90`](../ANNS/ChapterIII/ComplexSpacePeak.lean#L44) |
| [III.2.91](THEOREM_INDEX.md#iii-2-91) | 連結コンパクト複素空間上での定数性 | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_91`](../ANNS/ChapterIII/ComplexSpacePeak.lean#L49) |
| [III.2.92](THEOREM_INDEX.md#iii-2-92) | 両符号が多重劣調和でも多重調和延長を持たない被約平面三重点 | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.question_2_92`](../ANNS/ChapterIII/NegativePluriharmonic.lean#L64) |
| [III.2.93](THEOREM_INDEX.md#iii-2-93) | 定義　多重極集合、完全多重極集合と局所完全多重極集合 | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_93`](../ANNS/ChapterIII/AnalyticPluripolar.lean#L61) |
| [III.2.94](THEOREM_INDEX.md#iii-2-94) | 閉多重極集合上の除去可能性と交差での反例 | 452 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94`](../ANNS/ChapterIII/RemovePluripolar.lean#L43) |
| [III.2.95](THEOREM_INDEX.md#iii-2-95) | 連結複素多様体から閉多重極集合を除いた補集合の連結性 | 453 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.remark_2_95`](../ANNS/ChapterIII/PolarConnected.lean#L59) |
| [III.2.96](THEOREM_INDEX.md#iii-2-96) | 仮定付き　純次元の閉解析的部分集合の積分カレント | 453 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96`](../ANNS/ChapterIII/AnalyticIntegration.lean#L64) |
| [III.2.97](THEOREM_INDEX.md#iii-2-97) | 台と解析的部分集合との交わりだけがコンパクトな場合の積分 | 454 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.remark_2_97`](../ANNS/ChapterIII/TraceComparison.lean#L63) |
| [III.2.98](THEOREM_INDEX.md#iii-2-98) | 仮定付き　因子の積分カレント、局所有限性と半正値性 | 454 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98`](../ANNS/ChapterIII/WeilIntegration.lean#L86) |
| [III.2.99](THEOREM_INDEX.md#iii-2-99) | 仮定付き　Lelong–Poincaré の公式、特異な零因子を含む大域版 | 454 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99`](../ANNS/ChapterIII/LelongPoincareManifold.lean#L97) |
| [III.2.100](THEOREM_INDEX.md#iii-2-100) | 局所ポテンシャルによる正閉カレントの引き戻しと制限 | 455 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.remark_2_100`](../ANNS/ChapterIII/GlobalPotentialPullback.lean#L55) |
| [III.2.101](THEOREM_INDEX.md#iii-2-101) | 二つの座標軸の横断的な積と原点の質量 1 | 456 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.example_2_101`](../ANNS/ChapterIII/TransverseIntersection.lean#L64) |
| [III.2.102](THEOREM_INDEX.md#iii-2-102) | 定義　Lelong 数と座標不変性、ddᶜ と主因子の消滅位数 | 456 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_102`](../ANNS/ChapterIII/LelongManifold.lean#L48) |
| [III.2.103](THEOREM_INDEX.md#iii-2-103) | 仮定付き　Siu 分解、上位集合の解析性、係数の特徴づけと残余項 | 457 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_of_analyticity`](../ANNS/ChapterIII/SiuViaLocalPotentials.lean#L86) |
| [III.2.104](THEOREM_INDEX.md#iii-2-104) | 正則関数の有限系の Lelong 数、生成系の変更、滑らかでない残余カレント | 457 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.remark_2_104`](../ANNS/ChapterIII/SystemLelongNumber.lean#L87) |
| [III.2.105](THEOREM_INDEX.md#iii-2-105) | 複素線形 Hodge 星と ∂̄・∂ₕ・L の随伴 | 459 | 902 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_105`](../ANNS/ChapterIII/HodgeAdjointExercise.lean#L83) |
| [III.2.106](THEOREM_INDEX.md#iii-2-106) | 中野の恒等式とコンパクト台での二次形式評価 | 459 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_106`](../ANNS/ChapterIII/TypedNakano.lean#L89) |
| [III.2.107](THEOREM_INDEX.md#iii-2-107) | 完備 Kähler 多様体の L² 存在定理 | 461 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_107`](../ANNS/ChapterIII/CompleteKahlerExistence.lean#L69) |
| [III.2.108](THEOREM_INDEX.md#iii-2-108) | 可変下界・逆曲率の評価と最小ノルム解 | 461 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.remark_2_108`](../ANNS/ChapterIII/CompleteKahlerWeight.lean#L90) |
| [III.2.109](THEOREM_INDEX.md#iii-2-109) | 曲率と Λ の交換子の単項式への作用 | 462 | 903 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_109`](../ANNS/ChapterIII/CurvatureEigenExercise.lean#L76) |
| [III.2.110](THEOREM_INDEX.md#iii-2-110) | 正則最高次数での L² 密度の比較 | 462 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_110`](../ANNS/ChapterIII/TopDegreeDensities.lean#L72) |
| [III.2.111](THEOREM_INDEX.md#iii-2-111) | 完備とは限らない底計量での最高次数の L² 評価 | 463 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_111`](../ANNS/ChapterIII/TopDegreeEstimate.lean#L61) |
| [III.2.112](THEOREM_INDEX.md#iii-2-112) | 定義　特異 Hermite 計量と曲率カレント、枠内での正則化と積分 | 464 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.definition_2_112`](../ANNS/ChapterIII/SingularMetricEquality.lean#L60) |
| [III.2.113](THEOREM_INDEX.md#iii-2-113) | 仮定付き　特異 Hermite 計量での Hörmander 評価 (187) | 464 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113`](../ANNS/ChapterIII/SingularHormanderTheorem.lean#L77) |
| [III.2.114](THEOREM_INDEX.md#iii-2-114) | Dolbeault–Grothendieck の補題 | 468 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114`](../ANNS/ChapterIII/DolbeaultGrothendieckCurrents.lean#L110) |
| [III.2.115](THEOREM_INDEX.md#iii-2-115) | 定義　Dolbeault コホモロジーとコンパクト台、商位相 | 468 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.Dol`](../ANNS/ChapterIII/DolbeaultCohomology.lean#L59) |
| [III.2.116](THEOREM_INDEX.md#iii-2-116) | Dolbeault 同型 | 469 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.theorem_2_116`](../ANNS/ChapterIII/DolbeaultIsomorphism.lean#L80) |
| [III.2.117](THEOREM_INDEX.md#iii-2-117) | 球全体での Dolbeault コホモロジーの消滅 | 469 | — | [`ANNS.ChapterIII.ComplexGeometry.Domains.example_2_117`](../ANNS/ChapterIII/DolbeaultBall.lean#L39) |
| [III.2.118](THEOREM_INDEX.md#iii-2-118) | (1,1) 次の ∂∂̄ 補題 | 470 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_118_general`](../ANNS/ChapterIII/GeneralOneOnePotentials.lean#L74) |
| [III.2.119](THEOREM_INDEX.md#iii-2-119) | 小平消滅定理 | 471 | — | [`ANNS.ChapterIII.ComplexGeometry.Kodaira.theorem_2_119`](../ANNS/ChapterIII/KodairaVanishing.lean#L53) |
| [III.2.120](THEOREM_INDEX.md#iii-2-120) | Dolbeault 複体の Hodge 分解と調和代表 | 471 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_120`](../ANNS/ChapterIII/CompactDolbeaultHodge.lean#L93) |
| [III.2.121](THEOREM_INDEX.md#iii-2-121) | コンパクトな場合の有限次元性と Serre 双対 | 473 | — | [`ANNS.ChapterIII.ComplexGeometry.Serre.duality`](../ANNS/ChapterIII/SerreGlobalDuality.lean#L48) |
| [III.2.123](THEOREM_INDEX.md#iii-2-123) | 定義　ユニタリ平坦構造と平坦計量 | 474 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Flat.definition_2_123`](../ANNS/ChapterIII/UnitaryFlatFrames.lean#L66) |
| [III.2.124](THEOREM_INDEX.md#iii-2-124) | ユニタリ平坦係数の Kähler 恒等式と調和空間の型分解 | 475 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.proposition_2_124`](../ANNS/ChapterIII/UnitaryHodgeSymmetry.lean#L79) |
| [III.2.125](THEOREM_INDEX.md#iii-2-125) | コンパクト Kähler 多様体の ∂∂̄ 補題 | 475 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_125`](../ANNS/ChapterIII/FlatDoubleLemma.lean#L59) |
| [III.2.126](THEOREM_INDEX.md#iii-2-126) | コホモロジーの標準 Hodge 分解、Betti 数と Kähler 類 | 476 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.corollary_2_126`](../ANNS/ChapterIII/DolbeaultHodgeSymmetry.lean#L77) |
| [III.2.157](THEOREM_INDEX.md#iii-2-157) | 定義　正則凸包、正則凸性、Stein 空間と Stein 多様体 | 498 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.definition_2_157`](../ANNS/ChapterIII/SteinSpaceNumbers.lean#L31) |
| [III.2.162](THEOREM_INDEX.md#iii-2-162) | 正則凸性で表した擬凸領域上の岡–Cartan の基本定理 A・B | 504 | — | [`ANNS.ChapterIII.Cartan.theorem_2_162`](../ANNS/ChapterIII/CartanDomainNumber.lean#L27) |
| [III.2.163](THEOREM_INDEX.md#iii-2-163) | 岡の第二連接定理を一般の複素空間に移す | 507 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163`](../ANNS/ChapterIII/ComplexSecondCoherence.lean#L54) |
| [III.2.164](THEOREM_INDEX.md#iii-2-164) | 周囲のイデアルの商と逆像層の比較 | 507 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.remark_2_164`](../ANNS/ChapterIII/IdealInverseImage.lean#L53) |
| [III.2.165](THEOREM_INDEX.md#iii-2-165) | 非被約を許す Stein 空間上の岡–Cartan の基本定理 A・B | 508 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165`](../ANNS/ChapterIII/SteinSpaceNumbers.lean#L45) |
| [III.2.169](THEOREM_INDEX.md#iii-2-169) | Grauert の固有直像定理 | 509 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169`](../ANNS/ChapterIII/ProperDirectImage.lean#L43) |
| [III.2.174](THEOREM_INDEX.md#iii-2-174) | コンパクト複素空間上の Cartan–Serre 有限性 | 513 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.theorem_2_174`](../ANNS/ChapterIII/CartanSerreNumber.lean#L27) |
