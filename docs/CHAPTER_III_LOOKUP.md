# Chapter III　番号別早見表

番号から証明の範囲へ、宣言名から Lean の該当行へ移動できます。列の数字は印刷ページです。
演習には Appendix の解答開始ページを載せています。定義・記号には「定義」を付けました。
各行に一つの宣言を示しています。関連する主要な宣言は `python3 scripts/lookup.py III.1.41 --lean` のように検索できます。

[使い方と適用範囲](CHAPTER_III.ja.md) ・ [全章の索引](THEOREM_INDEX.md)

[English](CHAPTER_III_LOOKUP.en.md)

§1 の III.1.1–45 と §2.1–2.3 の III.2.1–26 を収録しています。III.1.37 は式 (135) など数学的内容に限ります。
[式 (120)–(128)、(138)–(153)、(395) と本文5か所の補足表](CHAPTER_III_SUPPLEMENT.md) も参照できます。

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
