# Chapter III　番号別早見表

番号から証明の範囲へ、宣言名から Lean の該当行へ移動できます。列の数字は印刷ページです。
演習には Appendix の解答開始ページを載せています。定義・記号には「定義」を付けました。
各行に一つの宣言を示しています。関連する主要な宣言は `python3 scripts/lookup.py III.1.41 --lean` のように検索できます。

[使い方と適用範囲](CHAPTER_III.ja.md) ・ [全章の索引](THEOREM_INDEX.md)

[English](CHAPTER_III_LOOKUP.en.md)

III.1.1–45、III.2.1–209（Question 2件を除く）、III.3.1–24・26–30、章末問題 III.1–3 の全番号に対応します。部分形式化の範囲と仮定は各項目で確認できます。III.1.37 は式 (135) など数学的内容に限ります。
III.2.55 の適合三角形分割は実解析的三角形分割の構成を含みます。III.2.72 では全体を一つの射で解消し、相対コンパクトな各開集合への制限が有限段に分解します。大域的な中心の順序も開集合への制限と両立します。[反例](RESOLUTION.ja.md)は全空間で一つの自然数列を要求した旧入力に対するものです。III.2.71 の主化は任意次元でコンパクト集合の近傍について証明しています。被約曲線や特異点ごとに正規交差超曲面となる被約空間では特異点解消も得られます。III.2.100 の特異解析集合への制限には、正則部分の誘導体積に関する局所可積分性を使います。滑らかな固有モデルは不要です。補足表の式 (202) と (203) では、整数基本サイクルを構成して証明します。[追加仮定と使用箇所の一覧](ASSUMPTIONS.md)で個々の前提を確認できます。
[式 (120)–(135)、(138)–(186)、(196)–(204)、(218)–(220)、(229)–(230)、(246)、(395) と本文5か所の補足表](CHAPTER_III_SUPPLEMENT.md) も参照できます。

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
| [III.2.53](THEOREM_INDEX.md#iii-2-53) | フェルマー三次曲線の非特異性 | 430 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Diagonal.fermat_genus`](../ANNS/ChapterIII/PlaneCurveExamples.lean#L78) |
| [III.2.54](THEOREM_INDEX.md#iii-2-54) | 有限正則写像の次元比較 | 430 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.lemma_2_54`](../ANNS/ChapterIII/FiniteMapDimension.lean#L68) |
| [III.2.55](THEOREM_INDEX.md#iii-2-55) | 実解析的な三角形分割と解析的部分集合の同時細分 | 431 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55_global`](../ANNS/ChapterIII/WeierstrassComplexGlobal.lean#L27) |
| [III.2.56](THEOREM_INDEX.md#iii-2-56) | 三角形分割からの近傍の強変形収縮と整係数ホモロジー | 431 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_pair_global`](../ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean#L19) |
| [III.2.57](THEOREM_INDEX.md#iii-2-57) | Łojasiewicz の勾配不等式 | 432 | — | [`ANNS.ChapterIII.GradientGraph.theorem_2_57`](../ANNS/ChapterIII/GradientGraphTheorem.lean#L63) |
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
| [III.2.71](THEOREM_INDEX.md#iii-2-71) | 連接イデアルの大域的主化とコンパクト集合の近傍での対数的解消 | 441 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.theorem_2_71_global`](../ANNS/ChapterIII/SyncGlobalLog.lean#L55) |
| [III.2.72](THEOREM_INDEX.md#iii-2-72) | 局所有限な順序付きブローアップによる特異点解消 | 442 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.theorem_2_72_ordered`](../ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean#L58) |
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
| [III.2.88](THEOREM_INDEX.md#iii-2-88) | Fornæss–Narasimhan の円板判定 | 450 | — | [`ANNS.ChapterIII.DiskExtension.theorem_2_88`](../ANNS/ChapterIII/DiskCriterionTheorem.lean#L32) |
| [III.2.89](THEOREM_INDEX.md#iii-2-89) | 正則切断の絶対値自乗和の対数 | 451 | 902 | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89`](../ANNS/ChapterIII/LogSectionPotentials.lean#L68) |
| [III.2.90](THEOREM_INDEX.md#iii-2-90) | 複素空間の局所最大値原理 | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90`](../ANNS/ChapterIII/ComplexSpacePeak.lean#L44) |
| [III.2.91](THEOREM_INDEX.md#iii-2-91) | 連結コンパクト複素空間上での定数性 | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_91`](../ANNS/ChapterIII/ComplexSpacePeak.lean#L49) |
| [III.2.93](THEOREM_INDEX.md#iii-2-93) | 定義　多重極集合、完全多重極集合と局所完全多重極集合 | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_93`](../ANNS/ChapterIII/AnalyticPluripolar.lean#L61) |
| [III.2.94](THEOREM_INDEX.md#iii-2-94) | 閉多重極集合上の除去可能性と交差での反例 | 452 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94`](../ANNS/ChapterIII/RemovePluripolar.lean#L43) |
| [III.2.95](THEOREM_INDEX.md#iii-2-95) | 連結複素多様体から閉多重極集合を除いた補集合の連結性 | 453 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.remark_2_95`](../ANNS/ChapterIII/PolarConnected.lean#L59) |
| [III.2.96](THEOREM_INDEX.md#iii-2-96) | 純次元の閉解析的部分集合の積分カレント | 453 | — | [`ANNS.ChapterIII.RegularIntegration.theorem_2_96`](../ANNS/ChapterIII/RegularIntegralTheorem.lean#L79) |
| [III.2.97](THEOREM_INDEX.md#iii-2-97) | 台と解析的部分集合との交わりだけがコンパクトな場合の積分 | 454 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.remark_2_97`](../ANNS/ChapterIII/TraceComparison.lean#L63) |
| [III.2.98](THEOREM_INDEX.md#iii-2-98) | 因子の積分カレント、局所有限性と半正値性 | 454 | — | [`ANNS.ChapterIII.RegularIntegration.remark_2_98`](../ANNS/ChapterIII/RegularDivisorCurrent.lean#L77) |
| [III.2.99](THEOREM_INDEX.md#iii-2-99) | Lelong–Poincaré の公式と零因子の積分カレント（特異な場合を含む） | 454 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_direct`](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70) |
| [III.2.100](THEOREM_INDEX.md#iii-2-100) | 特異解析集合への正閉カレントの制限と局所ポテンシャルの引き戻し | 455 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.remark_2_100`](../ANNS/ChapterIII/RegularLocusWedge.lean#L89) |
| [III.2.101](THEOREM_INDEX.md#iii-2-101) | 二つの座標軸の横断的な積と原点の質量 1 | 456 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.example_2_101`](../ANNS/ChapterIII/TransverseIntersection.lean#L64) |
| [III.2.102](THEOREM_INDEX.md#iii-2-102) | 定義　Lelong 数と座標不変性、ddᶜ と主因子の消滅位数 | 456 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_102`](../ANNS/ChapterIII/LelongManifold.lean#L48) |
| [III.2.103](THEOREM_INDEX.md#iii-2-103) | Siu 分解と素因子の積分カレント、上位集合の解析性、係数と残余項 | 457 | — | [`ANNS.ChapterIII.SiuLevels.theorem_2_103_direct`](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) |
| [III.2.104](THEOREM_INDEX.md#iii-2-104) | 正則関数の有限系の Lelong 数、生成系の変更、滑らかでない残余カレント | 457 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.remark_2_104`](../ANNS/ChapterIII/SystemLelongNumber.lean#L87) |
| [III.2.105](THEOREM_INDEX.md#iii-2-105) | 複素線形 Hodge 星と ∂̄・∂ₕ・L の随伴 | 459 | 902 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_105`](../ANNS/ChapterIII/HodgeAdjointExercise.lean#L83) |
| [III.2.106](THEOREM_INDEX.md#iii-2-106) | 中野の恒等式とコンパクト台での二次形式評価 | 459 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_106`](../ANNS/ChapterIII/TypedNakano.lean#L89) |
| [III.2.107](THEOREM_INDEX.md#iii-2-107) | 完備 Kähler 多様体の L² 存在定理 | 461 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_107`](../ANNS/ChapterIII/CompleteKahlerExistence.lean#L69) |
| [III.2.108](THEOREM_INDEX.md#iii-2-108) | 可変下界・逆曲率の評価と最小ノルム解 | 461 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.remark_2_108`](../ANNS/ChapterIII/CompleteKahlerWeight.lean#L90) |
| [III.2.109](THEOREM_INDEX.md#iii-2-109) | 曲率と Λ の交換子の単項式への作用 | 462 | 903 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_109`](../ANNS/ChapterIII/CurvatureEigenExercise.lean#L76) |
| [III.2.110](THEOREM_INDEX.md#iii-2-110) | 正則最高次数での L² 密度の比較 | 462 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_110`](../ANNS/ChapterIII/TopDegreeDensities.lean#L72) |
| [III.2.111](THEOREM_INDEX.md#iii-2-111) | 完備とは限らない底計量での最高次数の L² 評価 | 463 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_111`](../ANNS/ChapterIII/TopDegreeEstimate.lean#L61) |
| [III.2.112](THEOREM_INDEX.md#iii-2-112) | 定義　特異 Hermite 計量と曲率カレント、枠内での正則化と積分 | 464 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.definition_2_112`](../ANNS/ChapterIII/SingularMetricEquality.lean#L60) |
| [III.2.113](THEOREM_INDEX.md#iii-2-113) | 特異 Hermite 計量での Hörmander 評価 (187) | 464 | — | [`ANNS.ChapterIII.MetricRegularization.estimate_187`](../ANNS/ChapterIII/MetricExhaustionTheorems.lean#L55) |
| [III.2.114](THEOREM_INDEX.md#iii-2-114) | Dolbeault–Grothendieck の補題 | 468 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114`](../ANNS/ChapterIII/DolbeaultGrothendieckCurrents.lean#L110) |
| [III.2.115](THEOREM_INDEX.md#iii-2-115) | 定義　Dolbeault コホモロジーとコンパクト台、商位相 | 468 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.Dol`](../ANNS/ChapterIII/DolbeaultCohomology.lean#L59) |
| [III.2.116](THEOREM_INDEX.md#iii-2-116) | Dolbeault 同型 | 469 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.theorem_2_116`](../ANNS/ChapterIII/DolbeaultIsomorphism.lean#L80) |
| [III.2.117](THEOREM_INDEX.md#iii-2-117) | 球全体での Dolbeault コホモロジーの消滅 | 469 | — | [`ANNS.ChapterIII.ComplexGeometry.Domains.example_2_117`](../ANNS/ChapterIII/DolbeaultBall.lean#L39) |
| [III.2.118](THEOREM_INDEX.md#iii-2-118) | (1,1) 次の ∂∂̄ 補題 | 470 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_118_general`](../ANNS/ChapterIII/GeneralOneOnePotentials.lean#L74) |
| [III.2.119](THEOREM_INDEX.md#iii-2-119) | 小平消滅定理 | 471 | — | [`ANNS.ChapterIII.ComplexGeometry.Kodaira.theorem_2_119`](../ANNS/ChapterIII/KodairaVanishing.lean#L53) |
| [III.2.120](THEOREM_INDEX.md#iii-2-120) | Dolbeault 複体の Hodge 分解と調和代表 | 471 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_120`](../ANNS/ChapterIII/CompactDolbeaultHodge.lean#L93) |
| [III.2.121](THEOREM_INDEX.md#iii-2-121) | コンパクトな場合の有限次元性と Serre 双対 | 473 | — | [`ANNS.ChapterIII.ComplexGeometry.Serre.duality`](../ANNS/ChapterIII/SerreGlobalDuality.lean#L48) |
| [III.2.122](THEOREM_INDEX.md#iii-2-122) | 有限局所自由層の Čech コホモロジーの縮小判定 | 473 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech.locally_free`](../ANNS/ChapterIII/CoherentCechShrinking.lean#L93) |
| [III.2.123](THEOREM_INDEX.md#iii-2-123) | 定義　ユニタリ平坦構造と平坦計量 | 474 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Flat.definition_2_123`](../ANNS/ChapterIII/UnitaryFlatFrames.lean#L66) |
| [III.2.124](THEOREM_INDEX.md#iii-2-124) | ユニタリ平坦係数の Kähler 恒等式と調和空間の型分解 | 475 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.proposition_2_124`](../ANNS/ChapterIII/UnitaryHodgeSymmetry.lean#L79) |
| [III.2.125](THEOREM_INDEX.md#iii-2-125) | コンパクト Kähler 多様体の ∂∂̄ 補題 | 475 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_125`](../ANNS/ChapterIII/FlatDoubleLemma.lean#L59) |
| [III.2.126](THEOREM_INDEX.md#iii-2-126) | コホモロジーの標準 Hodge 分解、Betti 数と Kähler 類 | 476 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.corollary_2_126`](../ANNS/ChapterIII/DolbeaultHodgeSymmetry.lean#L77) |
| [III.2.127](THEOREM_INDEX.md#iii-2-127) | 種数からの Hodge 数と正則 1 形式の次元 | 477 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_127`](../ANNS/ChapterIII/SurfaceHodgeNumbers.lean#L81) |
| [III.2.128](THEOREM_INDEX.md#iii-2-128) | 複素射影空間の Betti 数と Hodge 数 | 477 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_128`](../ANNS/ChapterIII/ProjectiveHodgeNumbers.lean#L69) |
| [III.2.129](THEOREM_INDEX.md#iii-2-129) | 対角収縮の Hopf 曲面と Kähler 計量の非存在 | 477 | — | [`ANNS.ChapterIII.ProjectiveTopology.Hopf.hopf_surface`](../ANNS/ChapterIII/HopfSurface.lean#L71) |
| [III.2.130](THEOREM_INDEX.md#iii-2-130) | ユニタリ平坦構造の一意性 | 478 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lemma_2_130`](../ANNS/ChapterIII/UnitaryPicardInjection.lean#L63) |
| [III.2.131](THEOREM_INDEX.md#iii-2-131) | 実第一 Chern 類の消滅とユニタリ平坦性 | 478 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness.proposition_2_131`](../ANNS/ChapterIII/UnitaryLineCriterion.lean#L143) |
| [III.2.132](THEOREM_INDEX.md#iii-2-132) | コンパクト台付き Serre 双対と六つの条件 | 479 | — | [`ANNS.ChapterIII.SupportDuality.theorem_2_132_manifold`](../ANNS/ChapterIII/SerreActionIndependence.lean#L75) |
| [III.2.133](THEOREM_INDEX.md#iii-2-133) | 定義　乗数イデアル層、局所可積分性と標準的な重み | 481 | — | [`ANNS.ChapterIII.ComplexGeometry.Multiplier.ideal`](../ANNS/ChapterIII/MultiplierSheaf.lean#L29) |
| [III.2.134](THEOREM_INDEX.md#iii-2-134) | Nadel の連接性定理（一般の複素多様体・特異 Hermitian 直線束） | 482 | — | [`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134`](../ANNS/ChapterIII/NadelIntrinsicCoherence.lean#L48) |
| [III.2.135](THEOREM_INDEX.md#iii-2-135) | Nadel の消滅定理 | 483 | — | [`ANNS.ChapterIII.MetricRegularization.nadel`](../ANNS/ChapterIII/MetricExhaustionTheorems.lean#L76) |
| [III.2.136](THEOREM_INDEX.md#iii-2-136) | 小平の埋め込み定理 | 483 | — | [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.theorem_2_136`](../ANNS/ChapterIII/KodairaEmbeddingTheorem.lean#L76) |
| [III.2.137](THEOREM_INDEX.md#iii-2-137) | 定義　第一 Chern 類の核と正則指数完全列 | 486 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.definition_2_137`](../ANNS/ChapterIII/PicardExactSequence.lean#L60) |
| [III.2.138](THEOREM_INDEX.md#iii-2-138) | コンパクト Kähler 多様体の Pic⁰ とユニタリ平坦性 | 486 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.proposition_2_138`](../ANNS/ChapterIII/PicardTorusTheorem.lean#L56) |
| [III.2.139](THEOREM_INDEX.md#iii-2-139) | 因子の積分カレントと実第一 Chern 類 | 486 | — | [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139_direct`](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L54) |
| [III.2.140](THEOREM_INDEX.md#iii-2-140) | 有効因子に付随する標準特異計量 | 487 | — | [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.example_2_140`](../ANNS/ChapterIII/DivisorSingularMetric.lean#L59) |
| [III.2.141](THEOREM_INDEX.md#iii-2-141) | コンパクト Riemann 面の次数準同型と射影直線上の分類 | 488 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_integral`](../ANNS/ChapterIII/CurveIntegralDegree.lean#L61) |
| [III.2.142](THEOREM_INDEX.md#iii-2-142) | 定義　コンパクトな解析曲線と直線束の交点数 | 488 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.integral198_eq`](../ANNS/ChapterIII/CurveCurrentInvariance.lean#L54) |
| [III.2.143](THEOREM_INDEX.md#iii-2-143) | 横断的な交点の個数と正の係数による重み付き計数 | 489 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.transverse_count`](../ANNS/ChapterIII/CurveNormalizedIntersection.lean#L66) |
| [III.2.144](THEOREM_INDEX.md#iii-2-144) | 定義　コンパクトな台を持つ因子との双加法的な交点数 | 489 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair`](../ANNS/ChapterIII/CurveNormalizedIntersection.lean#L48) |
| [III.2.145](THEOREM_INDEX.md#iii-2-145) | 自己交点数と正則法線束 | 489 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.example_2_145`](../ANNS/ChapterIII/AdjunctionSelf.lean#L45) |
| [III.2.146](THEOREM_INDEX.md#iii-2-146) | コンパクト台因子の計量と第一 Chern 類 | 490 | — | [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.lemma_2_146`](../ANNS/ChapterIII/CompactDivisorComparison.lean#L64) |
| [III.2.147](THEOREM_INDEX.md#iii-2-147) | Hartogs 図形の積分表示と球の延長定理 | 492 | — | [`ANNS.ChapterIII.Hartogs.Figure.example_2_147`](../ANNS/ChapterIII/HartogsExample.lean#L50) |
| [III.2.148](THEOREM_INDEX.md#iii-2-148) | 境界の Levi 形式と正則関数 | 494 | — | [`ANNS.ChapterIII.Cartan.Boundary.Supporting.positive_pole`](../ANNS/ChapterIII/BoundaryPole.lean#L86) |
| [III.2.149](THEOREM_INDEX.md#iii-2-149) | 凹な境界をもつ相対コンパクト領域の閉包の連結開近傍上の定数性 | 494 | 903 | [`ANNS.ChapterIII.Cartan.Boundary.Concavity.NegativeBoundary.constant`](../ANNS/ChapterIII/ConcaveMaximum.lean#L71) |
| [III.2.150](THEOREM_INDEX.md#iii-2-150) | 定義　強・弱 q 凸性と Levi 指数 | 495 | — | [`ANNS.ChapterIII.QConvexity.pass_iff`](../ANNS/ChapterIII/LeviIndex.lean#L128) |
| [III.2.151](THEOREM_INDEX.md#iii-2-151) | 定義　強・弱 q 凸空間および q 完備空間 | 495 | — | [`ANNS.ChapterIII.QConvexity.QConvex`](../ANNS/ChapterIII/QConvexExhaustion.lean#L33) |
| [III.2.152](THEOREM_INDEX.md#iii-2-152) | 球・コンパクト複素空間・閉部分空間 | 496 | — | [`ANNS.ChapterIII.QConvexity.strong_ball_q`](../ANNS/ChapterIII/CompactQCore.lean#L35) |
| [III.2.153](THEOREM_INDEX.md#iii-2-153) | 弱 1 完備 Kähler 多様体上の完備 Kähler 計量 | 496 | — | [`ANNS.ChapterIII.QConvexity.lemma_2_153`](../ANNS/ChapterIII/CompleteWeakOne.lean#L39) |
| [III.2.154](THEOREM_INDEX.md#iii-2-154) | 非コンパクト連結複素多様体の強 n 完備性 | 496 | — | [`ANNS.ChapterIII.QConvexity.RealModel.strong_n`](../ANNS/ChapterIII/OpenManifoldCompleteCore.lean#L54) |
| [III.2.155](THEOREM_INDEX.md#iii-2-155) | 強 1 完備多様体のコホモロジー消滅 | 497 | — | [`ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155`](../ANNS/ChapterIII/CompleteDolbeault.lean#L36) |
| [III.2.156](THEOREM_INDEX.md#iii-2-156) | 強 1 完備開集合による Leray 被覆 | 498 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.complete_leray`](../ANNS/ChapterIII/GrauertLeray.lean#L88) |
| [III.2.157](THEOREM_INDEX.md#iii-2-157) | 定義　正則凸包、正則凸性、Stein 空間と Stein 多様体 | 498 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.definition_2_157`](../ANNS/ChapterIII/SteinSpaceNumbers.lean#L31) |
| [III.2.158](THEOREM_INDEX.md#iii-2-158) | Grauert の境界拡大法 | 499 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.bumping`](../ANNS/ChapterIII/GrauertBumping.lean#L42) |
| [III.2.159](THEOREM_INDEX.md#iii-2-159) | 境界拡大によるコホモロジーの制限 | 503 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.Expansion.restriction_step`](../ANNS/ChapterIII/BumpDomains.lean#L83) |
| [III.2.160](THEOREM_INDEX.md#iii-2-160) | 強擬凸境界と局所自由係数の有限性 | 503 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.locally_free`](../ANNS/ChapterIII/BumpTheorem.lean#L66) |
| [III.2.161](THEOREM_INDEX.md#iii-2-161) | 滑らかな Dolbeault 形式と可算 Leray 被覆の商位相の一致 | 504 | — | [`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.remark_2_161`](../ANNS/ChapterIII/CechDolbeaultAgreement.lean#L78) |
| [III.2.162](THEOREM_INDEX.md#iii-2-162) | 正則凸性で表した擬凸領域上の岡–Cartan の基本定理 A・B | 504 | — | [`ANNS.ChapterIII.Cartan.theorem_2_162`](../ANNS/ChapterIII/CartanDomainNumber.lean#L27) |
| [III.2.163](THEOREM_INDEX.md#iii-2-163) | 岡の第二連接定理を一般の複素空間に移す | 507 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163`](../ANNS/ChapterIII/ComplexSecondCoherence.lean#L54) |
| [III.2.164](THEOREM_INDEX.md#iii-2-164) | 周囲のイデアルの商と逆像層の比較 | 507 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.remark_2_164`](../ANNS/ChapterIII/IdealInverseImage.lean#L53) |
| [III.2.165](THEOREM_INDEX.md#iii-2-165) | 非被約を許す Stein 空間上の岡–Cartan の基本定理 A・B | 508 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165`](../ANNS/ChapterIII/SteinSpaceNumbers.lean#L45) |
| [III.2.166](THEOREM_INDEX.md#iii-2-166) | 連接層の切断の Fréchet 位相 | 508 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentSections.frechet`](../ANNS/ChapterIII/CoherentSectionTopology.lean#L52) |
| [III.2.167](THEOREM_INDEX.md#iii-2-167) | 岡の第三連接性と正規化 | 509 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.normalization`](../ANNS/ChapterIII/NormalizationTheorem.lean#L62) |
| [III.2.168](THEOREM_INDEX.md#iii-2-168) | 尖点の正規化と弱正則関数 | 509 | 904 | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization.intrinsic`](../ANNS/ChapterIII/CuspNormalizationTheorem.lean#L51) |
| [III.2.169](THEOREM_INDEX.md#iii-2-169) | Grauert の固有直像定理 | 509 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169`](../ANNS/ChapterIII/ProperDirectImage.lean#L43) |
| [III.2.170](THEOREM_INDEX.md#iii-2-170) | Stein 分解 | 510 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.factorization`](../ANNS/ChapterIII/SteinFactorization.lean#L59) |
| [III.2.171](THEOREM_INDEX.md#iii-2-171) | 連接層の台と Remmert 固有像定理 | 510 | 904 | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.coherent_support`](../ANNS/ChapterIII/AnalyticNilSupport.lean#L39) |
| [III.2.172](THEOREM_INDEX.md#iii-2-172) | Chow の定理 | 511 | — | [`ANNS.ChapterIII.ComplexGeometry.Chow.chow`](../ANNS/ChapterIII/ChowProjective.lean#L47) |
| [III.2.173](THEOREM_INDEX.md#iii-2-173) | 連接層の Čech コホモロジーの縮小判定 | 513 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech.shrinking`](../ANNS/ChapterIII/CoherentCechShrinking.lean#L64) |
| [III.2.174](THEOREM_INDEX.md#iii-2-174) | コンパクト複素空間上の Cartan–Serre 有限性 | 513 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.theorem_2_174`](../ANNS/ChapterIII/CartanSerreNumber.lean#L27) |
| [III.2.175](THEOREM_INDEX.md#iii-2-175) | 強擬凸境界と連接係数の有限性 | 514 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.finite`](../ANNS/ChapterIII/BumpTheorem.lean#L58) |
| [III.2.176](THEOREM_INDEX.md#iii-2-176) | Koebe の一意化定理 | 515 | — | [`ANNS.ChapterIII.Uniformization.theorem_2_176`](../ANNS/ChapterIII/UniformKoebe.lean#L55) |
| [III.2.177](THEOREM_INDEX.md#iii-2-177) | コンパクト Riemann 面の射影性と直線束の正値性 | 516 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.theorem_2_177`](../ANNS/ChapterIII/CompactCurveProjectivity.lean#L51) |
| [III.2.178](THEOREM_INDEX.md#iii-2-178) | 普遍被覆の分類、正準束の次数と正則1形式から作るベクトル場の指数和 | 517 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.classification`](../ANNS/ChapterIII/CurveUniformizationCriterion.lean#L69) |
| [III.2.179](THEOREM_INDEX.md#iii-2-179) | 極を指定した有理型関数による劣準位集合上の Runge 近似 | 518 | — | [`ANNS.ChapterIII.CurveRunge.proposition_2_179`](../ANNS/ChapterIII/RungePuncturedCurve.lean#L78) |
| [III.2.181](THEOREM_INDEX.md#iii-2-181) | 強 1 凸多様体の正則凸性 | 519 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.one_convex`](../ANNS/ChapterIII/GrauertConvexity.lean#L43) |
| [III.2.182](THEOREM_INDEX.md#iii-2-182) | 大域正則関数で分離できない点の集合 | 520 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.equal_values`](../ANNS/ChapterIII/GrauertContraction.lean#L42) |
| [III.2.183](THEOREM_INDEX.md#iii-2-183) | 極大コンパクト解析的集合の収縮 | 521 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.contraction`](../ANNS/ChapterIII/GrauertContraction.lean#L49) |
| [III.2.184](THEOREM_INDEX.md#iii-2-184) | Remmert 簡約 | 523 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction.remmert_general`](../ANNS/ChapterIII/RemmertTheorem.lean#L44) |
| [III.2.185](THEOREM_INDEX.md#iii-2-185) | 有限集合の逆像を零点とする排尽関数 | 524 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.quadratic_exhaustion`](../ANNS/ChapterIII/ExhaustionTheorem.lean#L41) |
| [III.2.186](THEOREM_INDEX.md#iii-2-186) | 定義　例外集合と収縮 | 525 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional.IsExceptional`](../ANNS/ChapterIII/ExceptionalDefinition.lean#L41) |
| [III.2.187](THEOREM_INDEX.md#iii-2-187) | Grauert の例外集合判定 | 525 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.exceptional_iff`](../ANNS/ChapterIII/GrauertContraction.lean#L74) |
| [III.2.188](THEOREM_INDEX.md#iii-2-188) | イデアル冪に関する Rossi の単射性 | 526 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.rossi`](../ANNS/ChapterIII/GrauertRossi.lean#L33) |
| [III.2.189](THEOREM_INDEX.md#iii-2-189) | 稠密な Levi 葉をもつコンパクト実超曲面と正則関数 | 529 | — | [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.section_eq`](../ANNS/ChapterIII/LeviLeafConstant.lean#L46) |
| [III.2.190](THEOREM_INDEX.md#iii-2-190) | Grauert の弱 1 完備な非 Stein 領域 | 529 | — | [`ANNS.ChapterIII.GrauertTorus.weak_not_convex`](../ANNS/ChapterIII/GrauertWeakCore.lean#L47) |
| [III.2.191](THEOREM_INDEX.md#iii-2-191) | Nemirovski の定理 | 530 | — | [`ANNS.ChapterIII.Nemirovski.theorem_2_191`](../ANNS/ChapterIII/NemirovskiTheorem.lean#L67) |
| [III.2.192](THEOREM_INDEX.md#iii-2-192) | 大沢の Hartogs 型延長定理と境界の連結性 | 531 | — | [`ANNS.ChapterIII.Ohsawa.Hartogs.theorem_2_192`](../ANNS/ChapterIII/OhsawaHartogs.lean#L77) |
| [III.2.193](THEOREM_INDEX.md#iii-2-193) | 大沢の有界な Levi 跡の重みと最高次数の L² 解 | 533 | 904 | [`ANNS.ChapterIII.Ohsawa.Hartogs.exercise_from_192`](../ANNS/ChapterIII/OhsawaFromBoundary.lean#L66) |
| [III.2.194](THEOREM_INDEX.md#iii-2-194) | 大沢の Runge 型近似定理と標準切断による直極限 | 537 | — | [`ANNS.ChapterIII.Ohsawa.theorem_2_194`](../ANNS/ChapterIII/OhsawaRunge.lean#L63) |
| [III.2.195](THEOREM_INDEX.md#iii-2-195) | 大沢の補題と完備 Kähler 多様体上の L² 解 | 538 | — | [`ANNS.ChapterIII.Ohsawa.lemma_2_195`](../ANNS/ChapterIII/OhsawaLemma.lean#L61) |
| [III.2.196](THEOREM_INDEX.md#iii-2-196) | 因子補集合の厳密な排出関数と Lefschetz 写像による消滅 | 540 | — | [`ANNS.ChapterIII.Ohsawa.remark_2_196`](../ANNS/ChapterIII/OhsawaRemark.lean#L62) |
| [III.2.197](THEOREM_INDEX.md#iii-2-197) | ユニタリ平坦直線束の H⁰ の次元と正則自明性 | 541 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.lemma_2_197`](../ANNS/ChapterIII/FlatLineCriterionSections.lean#L61) |
| [III.2.198](THEOREM_INDEX.md#iii-2-198) | 風間の定理と射影の引き戻し | 542 | — | [`ANNS.ChapterIII.Kazama.Suspension.BaseCurve.kazama`](../ANNS/ChapterIII/KazamaTheorem.lean#L50) |
| [III.2.199](THEOREM_INDEX.md#iii-2-199) | 懸垂上の層コホモロジーと回転差分 | 542 | — | [`ANNS.ChapterIII.Kazama.Suspension.sheafZero`](../ANNS/ChapterIII/KazamaCohomologyZero.lean#L47) |
| [III.2.200](THEOREM_INDEX.md#iii-2-200) | 零切断の近傍と穴あき近傍の一次コホモロジー | 546 | — | [`ANNS.ChapterIII.Kazama.Suspension.germ_isomorphisms`](../ANNS/ChapterIII/KazamaNeighborhoodLimit.lean#L91) |
| [III.2.201](THEOREM_INDEX.md#iii-2-201) | 半径の損失と収束する芽 | 546 | — | [`ANNS.ChapterIII.Kazama.Suspension.discGerm_eq`](../ANNS/ChapterIII/KazamaGermCoefficient.lean#L43) |
| [III.2.202](THEOREM_INDEX.md#iii-2-202) | 漸近的正・漸近的零とトロイダル群 | 548 | — | [`ANNS.ChapterIII.Kazama.Toroidal.remark_2_202_of_norm`](../ANNS/ChapterIII/ToroidalClassification.lean#L85) |
| [III.2.203](THEOREM_INDEX.md#iii-2-203) | 大域 ∂∂̄ ポテンシャルとユニタリ平坦性 | 548 | — | [`ANNS.ChapterIII.Kazama.Suspension.Punctured.both_of_norm`](../ANNS/ChapterIII/KazamaFlatCriterion.lean#L66) |
| [III.2.204](THEOREM_INDEX.md#iii-2-204) | 上田評価 | 550 | — | [`ANNS.ChapterIII.UedaEstimate.Bundle.uniform_unique`](../ANNS/ChapterIII/UedaChosenClass.lean#L47) |
| [III.2.205](THEOREM_INDEX.md#iii-2-205) | 平坦直線束の全空間と開部分の正則関数 | 551 | — | [`ANNS.ChapterIII.FiberExpansion.Line.classification`](../ANNS/ChapterIII/FiberHZero.lean#L75) |
| [III.2.206](THEOREM_INDEX.md#iii-2-206) | 平坦直線束の放射型領域での係数類による消滅判定 | 553 | — | [`ANNS.ChapterIII.FiberExpansion.Line.coeff_criterion`](../ANNS/ChapterIII/FiberPlaneLeray.lean#L103) |
| [III.2.207](THEOREM_INDEX.md#iii-2-207) | 漸近零の場合の非 Hausdorff 性と無限次元性 | 554 | — | [`ANNS.ChapterIII.FiberExpansion.Line.asymptotic`](../ANNS/ChapterIII/FiberSharpTheorems.lean#L52) |
| [III.2.208](THEOREM_INDEX.md#iii-2-208) | 中間の場合の臨界半径と制限による消滅 | 554 | — | [`ANNS.ChapterIII.FiberExpansion.Line.intermediate`](../ANNS/ChapterIII/FiberSharpTheorems.lean#L64) |
| [III.2.209](THEOREM_INDEX.md#iii-2-209) | 有限位数の場合の Laurent 係数と基底の H¹ | 555 | — | [`ANNS.ChapterIII.FiberExpansion.Line.equation_246`](../ANNS/ChapterIII/FiberPeriodicTensor.lean#L61) |

## §3

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [III.3.1](THEOREM_INDEX.md#iii-3-1) | 連分数の近似分数と最良近似 | 558 | — | [`ANNS.ChapterIII.Dynamics.lemma_3_1`](../ANNS/ChapterIII/CircleConvergents.lean#L281) |
| [III.3.2](THEOREM_INDEX.md#iii-3-2) | 向きを保つ円周同相写像の回転数 | 559 | — | [`ANNS.ChapterIII.Dynamics.lemma_3_2_exists_lift`](../ANNS/ChapterIII/CircleRotationHomeomorph.lean#L26) |
| [III.3.3](THEOREM_INDEX.md#iii-3-3) | Denjoy の定理と一様回帰 | 560 | — | [`ANNS.ChapterIII.Dynamics.lemma_3_3`](../ANNS/ChapterIII/CircleDenjoy.lean#L103) |
| [III.3.4](THEOREM_INDEX.md#iii-3-4) | 円周微分同相の非特異エルゴード性 | 560 | — | [`ANNS.ChapterIII.Dynamics.theorem_3_4`](../ANNS/ChapterIII/CircleErgodic.lean#L101) |
| [III.3.5](THEOREM_INDEX.md#iii-3-5) | 実二次無理数の場合の Herman の円周線形化定理 | 561 | — | [`ANNS.ChapterIII.Dynamics.theorem_3_5`](../ANNSUedaBridge/HermanCircleCases.lean#L31) |
| [III.3.6](THEOREM_INDEX.md#iii-3-6) | 部分形式化　Diophantine 回転数と円周上の実解析的共役、不変曲線 (248) | 561 | — | [`ANNS.ChapterIII.Dynamics.remark_3_6_analytic`](../ANNSUedaBridge/HermanCircleCases.lean#L21) |
| [III.3.7](THEOREM_INDEX.md#iii-3-7) | 定義　不動点の乗数と分類 | 562 | — | [`ANNS.ChapterIII.Dynamics.types`](../ANNSUedaBridge/DynamicsMultiplier.lean#L39) |
| [III.3.8](THEOREM_INDEX.md#iii-3-8) | 超吸引不動点の Böttcher 座標 | 563 | — | [`ANNS.ChapterIII.Dynamics.theorem_3_8`](../ANNSUedaBridge/DynamicsBoettcher.lean#L27) |
| [III.3.9](THEOREM_INDEX.md#iii-3-9) | 三次多項式 3w − 4w³ の線形化 | 564 | 905 | [`ANNS.ChapterIV.Suspension.Koenigs.mini_3_9`](../ANNSUeda/Suspension/Koenigs.lean#L36) |
| [III.3.10](THEOREM_INDEX.md#iii-3-10) | Kœnigs と Siegel の線形化定理 | 564 | — | [`ANNS.ChapterIII.Dynamics.theorem_3_10`](../ANNSUedaBridge/DynamicsSiegel.lean#L39) |
| [III.3.11](THEOREM_INDEX.md#iii-3-11) | 円周の解析的線形化の必要十分条件（大域 Herman・局所 Brjuno） | 566 | — | [`ANNS.ChapterIII.Dynamics.remark_3_11_optimal`](../ANNSUedaBridge/HermanOptimal.lean#L22) |
| [III.3.12](THEOREM_INDEX.md#iii-3-12) | Brjuno–Yoccoz の線形化判定 | 566 | — | [`ANNS.ChapterIII.Dynamics.remark_3_12_unconditional`](../ANNSUedaBridge/BrjunoYoccoz.lean#L53) |
| [III.3.13](THEOREM_INDEX.md#iii-3-13) | Newton 補正、二次式からの移行、シュワルツ微分による Siegel の線形化 | 567 | — | [`ANNS.ChapterIII.Dynamics.herman`](../ANNSUedaBridge/HermanIdentification.lean#L61) |
| [III.3.14](THEOREM_INDEX.md#iii-3-14) | 強い Cremer 条件による小周期軌道と形式的線形化の発散 | 568 | — | [`ANNS.ChapterIII.SmallCycles.proposition_3_14`](../ANNSUedaBridge/SmallCyclesCremer.lean#L59) |
| [III.3.15](THEOREM_INDEX.md#iii-3-15) | 強い Cremer 条件を満たす角の集合の稠密 Gδ 性と Haar 測度零 | 569 | — | [`ANNS.ChapterIII.Dynamics.CremerMeasure.proposition_3_15_measure`](../ANNSUedaBridge/CremerMeasure.lean#L22) |
| [III.3.16](THEOREM_INDEX.md#iii-3-16) | 乗数 −1 の一次分数変換の線形化 | 570 | — | [`ANNS.ChapterIII.Dynamics.example_3_16`](../ANNS/ChapterIII/MobiusInvolution.lean#L89) |
| [III.3.17](THEOREM_INDEX.md#iii-3-17) | 定義　許容領域・充填・Siegel コンパクト集合 | 571 | — | [`ANNS.ChapterIII.Dynamics.Perez.SiegelCompactum`](../ANNS/ChapterIII/PerezCompactum.lean#L49) |
| [III.3.18](THEOREM_INDEX.md#iii-3-18) | Pérez-Marco の不変コンパクト集合の存在定理 | 571 | — | [`ANNS.ChapterIII.Dynamics.Perez.theorem_3_18`](../ANNSUedaBridge/PerezInvariantCompactum.lean#L27) |
| [III.3.19](THEOREM_INDEX.md#iii-3-19) | Hausdorff 極限と充填の不変性 | 572 | — | [`ANNS.ChapterIII.Dynamics.Perez.limit_contact`](../ANNS/ChapterIII/PerezHausdorff.lean#L22) |
| [III.3.20](THEOREM_INDEX.md#iii-3-20) | 外部円周写像の正則延長と向き | 573 | — | [`ANNS.ChapterIII.Dynamics.Perez.lemma_3_20`](../ANNS/ChapterIII/PerezRotationDynamics.lean#L51) |
| [III.3.21](THEOREM_INDEX.md#iii-3-21) | 外部写像と境界近くでの三つの一様評価 | 574 | — | [`ANNS.ChapterIII.Dynamics.Perez.lemma_3_21`](../ANNS/ChapterIII/PerezExteriorEstimates.lean#L37) |
| [III.3.22](THEOREM_INDEX.md#iii-3-22) | 面積定理と外部写像の Laurent 係数の評価 | 577 | — | [`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.lemma_3_22`](../ANNS/ChapterIII/PerezAreaTheorem.lean#L84) |
| [III.3.23](THEOREM_INDEX.md#iii-3-23) | 外部写像の収束、単位円をまたぐ正則延長と回転数の連続性 | 577 | — | [`ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.lemma_3_23_i`](../ANNS/ChapterIII/PerezNormalizedExterior.lean#L23) |
| [III.3.24](THEOREM_INDEX.md#iii-3-24) | 回転数が実二次無理数のときの Siegel 円板の境界接触 | 579 | — | [`ANNS.ChapterIII.Dynamics.Perez.proposition_3_24`](../ANNSUedaBridge/PerezBoundaryContact.lean#L23) |
| [III.3.26](THEOREM_INDEX.md#iii-3-26) | 線形化可能性と Siegel コンパクト集合の内点 | 581 | — | [`ANNS.ChapterIII.Dynamics.Perez.proposition_3_26`](../ANNS/ChapterIII/PerezLinearization.lean#L56) |
| [III.3.27](THEOREM_INDEX.md#iii-3-27) | III.3.18 で構成した Siegel コンパクト集合の周期点は原点のみ | 582 | — | [`ANNS.ChapterIII.Dynamics.Perez.proposition_3_27`](../ANNSUedaBridge/PerezOnlyPeriodic.lean#L17) |
| [III.3.28](THEOREM_INDEX.md#iii-3-28) | 外部写像のほとんど至る所での非接線極限 | 583 | — | [`ANNS.ChapterIII.Dynamics.Perez.lemma_3_28_angles`](../ANNS/ChapterIII/PerezAngleLimits.lean#L18) |
| [III.3.29](THEOREM_INDEX.md#iii-3-29) | 定義　外部調和測度とその台 | 584 | — | [`ANNS.ChapterIII.Dynamics.Perez.harmonic_measure_full`](../ANNS/ChapterIII/PerezRotationLimits.lean#L25) |
| [III.3.30](THEOREM_INDEX.md#iii-3-30) | Pérez-Marco の境界軌道定理（稠密な両側軌道と外部調和測度） | 584 | — | [`ANNS.ChapterIII.Dynamics.Perez.theorem_3_30`](../ANNSUedaBridge/PerezDenseBoundary.lean#L22) |

## 章末問題

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [III.Ex.1](THEOREM_INDEX.md#iii-ex-1) | Ehresmann の証明で正則に行えない操作 | 585 | 905 | [`ANNS.ChapterIII.EllipticVariation.exercise_3_1`](../ANNS/ChapterIII/EllipticVariationExercise.lean#L49) |
| [III.Ex.2](THEOREM_INDEX.md#iii-ex-2) | 章末問題 III.2　直線束の Riemann–Roch | 585 | 905 | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_iv`](../ANNS/ChapterIII/CurveRiemannRochFormula.lean#L64) |
| [III.Ex.3](THEOREM_INDEX.md#iii-ex-3) | 随伴公式と非特異平面曲線 | 585 | 906 | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve.Equation.exercise_3_iii`](../ANNS/ChapterIII/PlaneCurveExercise.lean#L67) |
