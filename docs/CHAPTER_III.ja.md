# 第III章　複素解析と複素幾何

[English](CHAPTER_III.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [全体の使い方](../README.ja.md)

[番号別早見表](CHAPTER_III_LOOKUP.md)から、§1 の45項目、§2 の207項目、[§3 の29項目](#local-dynamics)、章末演習 III.1–3 の計284項目の Lean 宣言を探せます。式番号は[補足表](CHAPTER_III_SUPPLEMENT.md)で区別しています。

## 宣言と用例の探し方

§2 の全209項目のうち、168項目は Lean 検証済み、39項目は定義・記法、2項目は原典参照です。収録した主要な結論に[一覧](ASSUMPTIONS.ja.md)の外部定理を仮定するものはありません。[III.2.55](#triangulations) は適合三角形分割を構成します。[III.2.72](RESOLUTION.ja.md) は任意の被約複素空間の局所有限な解消を与えます。全段を自然数順に並べるという旧入力 `DesingularizationInput` には反例があります。

```lean
import ANNS.ChapterIII.CurveProducts
import ANNS.ChapterIII.AffineDomains
import ANNS.ChapterIII.OpenConfigurations
import ANNS.ChapterIII.SmoothNeighborhoods
import ANNS.ChapterIII.CompactHomologyGeneral
import ANNS.ChapterIII.MarkedPrincipalizationInput
import ANNS.ChapterIII.SyncOrderedResolutionTheorem
import ANNS.ChapterIII.CupTriangulable
import ANNS.ChapterIII.WeierstrassMixedSystem
import ANNS.ChapterIII.TowerLocallyHypersurface
import ANNS.ChapterIII.SamuelCompactResolution
import ANNS.ChapterIII.CompactPartResolution
import ANNS.ChapterIII.LocalResolutionSNC
import ANNS.ChapterIII.NaturalTowerCounterexample
import ANNS.ChapterIII.StableStrategy

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check theorem_2_55_curves
#check remark_2_56_curves
#check analytic_pair_smooth
#check theorem_2_55_curve_power
#check theorem_2_55_open_configuration
#check complex_affine_arrangement
#check compact_homology_2_56
#check locally_contractible_subset
#check MixedPolynomialSystem.theorem_2_55
#check ANNS.ChapterIII.IntersectionCup.triangulable_of_pure
#check Marked.Synchronization.theorem_2_72_ordered
#check Marked.theorem_2_71
#check Marked.principalization_input
#check Marked.Samuel.compact_singular_resolution
#check Marked.CompactPart.finite_near
#check LocalBlowups.Compatible.log_singular
#check NaturalTower.Sheets.not_desingularizationInput
#check IdentityGluing.Neighbourhoods.connected_test
#check IdentityGluing.Neighbourhoods.locally_hypersurface_components
#check IdentityGluing.Neighbourhoods.mixed_components
#check Stationary.resolved_iff_settles
```

<a id="triangulations"></a>

### III.2.55–56　三角形分割・近傍・ホモロジー

**[本文431頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=449)の定理を使うには**、`import ANNS.ChapterIII.AnalyticNeighborhoodGlobal` と `open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` を指定します。純次元複素多様体 R の解析的部分集合を A、A に被約構造を入れた空間上の解析的部分集合を B₁,…,Bₘ とします。

- [`theorem_2_55_global`](../ANNS/ChapterIII/WeierstrassComplexGlobal.lean) が、A とすべての Bⱼ を部分複体とする R の局所有限な三角形分割を与えます。A への誘導分割は A がコンパクトなら有限です。R のコンパクト性は不要で、A は特異点をもっても空でも構いません。
- [`analytic_pair_global`](../ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean) は、A 上の解析的部分集合 C に対し、C に強変形収縮する **A 内の C の開近傍** を任意に小さく与えます。C 上の平坦直線束を同じ近傍に平坦同型を除いて一意に延長できます。A がコンパクトな場合には `compact_homology_global` から III.2.56 のホモロジーの結論を得ます。
- R の連接イデアルで定まる閉複素部分空間を周囲とする場合には `import ANNS.ChapterIII.WeierstrassClosedGlobal` の [`theorem_2_55_closed_space`](../ANNS/ChapterIII/WeierstrassClosedGlobal.lean) が使えます。この拡張では指定された周囲への閉埋め込みを用います。

[実解析的な場合の証明](../ANNS/ChapterIII/WeierstrassGlobal.lean)では、閉半解析的集合の局所有限族を扱います。コンパクトな部分ごとに三角形分割を作り、隣り合う部分の境界で共通細分を取って貼り合わせます。実解析的な零点集合にこれを適用すると `real_triangulation : RealTriangulation` を得ます。

**ホモロジーと局所可縮性**　A がコンパクトなら [`compact_homology_2_56 h ha hc q`](../ANNS/ChapterIII/CompactHomologyGeneral.lean) により、任意の次数 q で H_q(A, ℤ) が有限生成です。引数は `h : IsComplexSpace R`、`ha : AnalyticSubset R A`、`hc : IsCompact A` と次数です。R も A も特異点を許し、純次元性・被約性・三角形分割の仮定は不要です。周囲が複素多様体なら `compact_homology_manifold`、コンパクト複素空間自体なら `finite_homology_space` も使えます。

`locally_contractible_space` と `locally_contractible_subset` ではコンパクト性も不要です。各点の任意の近傍 U に対し、その内側に小さい近傍 V を取って包含写像 V → U を定数写像にホモトピックにできます。証明では III.2.57 の勾配不等式から局所レトラクションを構成します。さらに Mayer–Vietoris 完全列を使い、複素空間の開集合 V に含まれる任意のコンパクト集合 K について H_q(K, ℤ) → H_q(V, ℤ) の像の有限生成を得ます。[用例6件](../Examples/ExampleCompactHomology.lean)を参照してください。

**別の構成**　次の各場合にはそれぞれ独立した証明もあります。周囲に特異点を許す例や、直積・配置に合わせた構成を含みます。

- **R の各点で局所次元が1以下**　[`theorem_2_55_curves`](../ANNS/ChapterIII/CurveTriangulations.lean) は、A と A 上の指定した有限個の解析的部分集合に同時に適合する R の三角形分割を与えます。コンパクト性・連結性・被約性は不要で、特異点や孤立点も許します。
- **A の各点で局所次元が1以下**　[`remark_2_56_curves`](../ANNS/ChapterIII/CurveNeighborhoods.lean) は A 上で III.2.56 の全結論を与えます。指定した族の各解析的部分集合 C について得るのは、**C の A 内での近傍**です。一般の高次元の周囲 R 全体の分割は含みません。
- **同じ曲線の有限直積**　R を局所次元1以下の複素空間の有限直積と同相で同一視し、A とその上の指定した部分集合が[座標条件で決まる閉集合](../ANNS/ChapterIII/CoordinateLoci.lean)なら、[`theorem_2_55_curve_power`](../ANNS/ChapterIII/CurveProducts.lean) で周囲まで含む III.2.55 の結論が得られます。どの座標どうしが一致するか、各座標が曲線上の局所有限な解析的部分集合族のどの集合に属するかで決まる閉集合が対象です。部分対角集合や重複のある組全体を含みます。積の任意の解析的部分集合を扱う主張ではありません。
- **対称積と配置空間**　[曲線の有限対称積や配置空間](README-configuration.ja.md)で、指定した解析的部分集合への所属と座標の一致で決まる相対閉集合を同時に部分複体にできます。[`theorem_2_55_open_configuration`](../ANNS/ChapterIII/OpenConfigurations.lean) では、座標の置換で不変な任意の開領域を使えます。
- **任意次元のアフィン部分空間の配置**　[`complex_affine_arrangement`](../Examples/AffineDomains.lean) では、有限次元複素ベクトル空間の任意の開集合と有限個の複素アフィン部分空間との交わりを同時に部分複体にできます。[一般位置や余次元の制限はありません](README-affine.ja.md)。
- **多項式系**　ℂᵏ の任意の開集合で、有限個の複素多項式の共通零点集合と、さらに有限個の多項式系で切り出す部分集合を [`MixedPolynomialSystem.theorem_2_55`](../ANNS/ChapterIII/WeierstrassMixedSystem.lean) により同時に三角形分割できます。各座標の多項式を使う[有限写像による構成](../ANNS/ChapterIII/AnalyticPolynomialArrangements.lean)もあります。

[`Neighborhoods`](../ANNS/ChapterIII/AnalyticNeighborhood.lean) は、A 内で C の任意の近傍を指定したとき、その内側に C へ強変形収縮する開近傍 N が取れることを含みます。この同じ N に C 上の平坦直線束が延長でき、平坦同型を除いて一意です。構造群には U(1)、ℂˣ、ℂˣ の任意の部分群を取れます。

| 目的 | 使う宣言と仮定 |
| --- | --- |
| 周囲が複素1次元多様体 | `theorem_2_55_dimension_one` が1次元で III.2.55 の仮定に直接対応します。 |
| 複素曲線の分割 | `complex_curve_triangulable` は分割の存在を与えます。`complex_curve_subordinate` は局所有限な解析的部分集合族に適合し、各閉胞体が指定した近傍被覆の一員に収まる分割を与えます。 |
| mathlib の Riemann 面 | [`ANNS.ChapterIII.Triangulations.riemann_triangulable`](../ANNS/ChapterIII/RiemannSubordinate.lean) は ℂ をモデルとする Hausdorff・第2可算な複素多様体に使えます。 |
| 局所次元1以下の A の分割 | `analytic_curve_triangulable` は A 自体の分割、`intrinsic_triangulation_curves` は A 上の有限族との同時分割を与えます。 |
| 積と対角集合 | `curve_products` は異なる曲線の有限積にも使えます。同じ曲線の有限直積では `curve_power_cells` が座標条件で決まる閉集合に同時に適合する分割を与え、`curve_power_family` は有限族、`curve_collision_cells` は重複のある組全体を扱います。[積の用例](../Examples/CurveProducts.lean)を参照してください。 |
| この A 内の解析的部分集合 C 一つ | `analytic_pair_curves` が A 内での近傍を与えます。A がコンパクトなら `compact_homology_curves` が有限生成を与えます。 |
| 任意次元の滑らかな対 | [`analytic_pair_smooth`](../ANNS/ChapterIII/SmoothNeighborhoods.lean) は A と C がともに滑らかでそれぞれ純次元なら、C の A 内での近傍を与えます。コンパクト性は不要です。R と A がこの滑らかさと純次元の条件を満たすときは `smooth_neighborhoods` で A の R 内での近傍が得られます。 |
| 管状近傍 | [`complex_tube`](../ANNS/ChapterIII/ComplexTube.lean) は Hausdorff・第2可算な空間上の純次元の `Atlas` と純次元の部分多様体（`IsSubmanifold`）を使います。[`ANNS.ChapterIII.Triangulations.smooth_neighborhoods`](../ANNS/ChapterIII/NormalRetraction.lean) は周囲が Hausdorff・σコンパクトな有限次元実多様体への有限次元実多様体の滑らかな埋め込みに使えます。 |

[曲線の用例](../Examples/CurveTriangulations.lean)と[滑らかな対の用例](../Examples/SmoothNeighborhoods.lean)もあります。一般のコンパクト Hausdorff 空間には、局所可縮性があれば `ANNS.ChapterIII.FiniteHomology.locally_contractible` を使えます。式 (202)・(203) の[滑らかな向き付き分割](ASSUMPTIONS.ja.md#smooth-oriented-triangulation)は、III.2.55 の一般の三角形分割に依存せずに構成できます。

### 主化と特異点解消

**III.2.71 と式 (168)**　[`Marked.theorem_2_71`](../ANNS/ChapterIII/MarkedLogResolution.lean) は複素多様体のどの連結成分でも恒等的に零でない連接イデアルを、任意のコンパクト集合の近傍で主化します。式 (168) は引き戻した切断で生成されるイデアルの等式で、重複度も含みます。得られた因子の台と例外集合の和集合は単純正規交差です。従来の補題の引数 `PrincipalizationInput` には [`Marked.principalization_input`](../ANNS/ChapterIII/MarkedPrincipalizationInput.lean) を渡せます。

**III.2.72　任意の被約複素空間**　[`Marked.Synchronization.theorem_2_72_ordered`](../ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean) は複素多様体からの固有改変を与えます。正則部分上では同型で、特異集合の全逆像は単純正規交差です。同じ射が各相対コンパクト開集合の上で滑らかな閉中心の有限回のブローアップに分解できます。順序は全体に共通する有理数のラベルから決まります。[非同型の段だけを残す方法](RESOLUTION.ja.md#空間全体に共通する一つの解消)もあります。

**III.2.72　特異集合の各連結成分がコンパクトな場合**　被約複素空間で特異集合の各連結成分がコンパクトなら、[`resolve_compact_components`](../Examples/LocalResolutionSeries.lean) が自然数順の一つの解消塔を与えます。特異集合が連結かつ非コンパクトで、[非特異化に二つの塔を要する曲面](LOCAL_RESOLUTION_SERIES.ja.md)もあります。

**III.2.72　コンパクト集合の近傍**　被約複素空間の任意のコンパクト集合を含む一つの開近傍で、[`Marked.CompactPart.finite_near`](../Examples/CompactPartResolution.lean) が有限解消と対数的解消を与えます。特異集合が非コンパクトでも構いません。[局所的な分解](../Examples/LocalResolutionFactors.lean)と[大域的な貼り合わせ](../Examples/LocalResolutionSNC.lean)も扱います。貼り合わせには、有向な開被覆上で各解消の最終射が制限に関して両立することを仮定します。[解消の案内](RESOLUTION.ja.md)に仮定と旧版からの移行方法をまとめました。

**III.2.72　特異集合がコンパクトな場合**　被約複素空間 R の特異集合 S がコンパクトなら、[`Marked.Samuel.compact_singular_resolution`](../Examples/SamuelCompactResolution.lean) が有限回のブローアップによる解消を与えます。正則部分の上で同型になり、S の逆像は単純正規交差です。R のコンパクト性、特異点の孤立性、大域的な埋め込みは不要です。旧版の入力を使っていた場合は[反例と移行方法](RESOLUTION.ja.md)をご確認ください。

**局所モデルを使う場合**　[`mixed_components`](../ANNS/ChapterIII/TowerMixedComponents.lean) は、S の**各点** x で次のいずれかが成り立つ場合に特異点解消を与えます。

1. R の x での局所次元が1以下。
2. R が x の近くで正規交差の局所モデルをもつ。
3. S のうち x を含む連結成分がコンパクトで、**かつ** x の近くで R が複素多様体の超曲面として閉埋め込みできる。

点ごとに条件を変えられます。コンパクト性が必要なのは3番目の場合の x を含む成分だけです。周囲の複素多様体も点ごとに選べます。結論は滑らかな空間からの固有改変で、正則部分上で同型、S の全逆像が単純正規交差となり、各相対コンパクト開集合の上で非自明なブローアップは有限回です。

S の全連結成分が各々コンパクトで `Marked.LocallyHypersurface R` が成り立つなら [`locally_hypersurface_components`](../ANNS/ChapterIII/TowerLocallyHypersurface.lean) が使えます。孤立超曲面特異点が無限個ある場合も含みます。[`by_components`](../ANNS/ChapterIII/TowerComponentResolution.lean) は自然数順の一つの塔を構成する問題を S の各連結成分全体のある近傍での解消に帰着します。[`connected_test`](../ANNS/ChapterIII/TowerConnectedTest.lean) を使えば、R の開部分空間のうち**特異集合が空でなく連結**なものに限って証明すれば十分です。これらの[判定条件](../Examples/LocalHypersurfaces.lean)には局所的な解消が必要です。

**非コンパクトな特異集合と有限段階**　[`Stationary.resolved_iff_settles`](../ANNS/ChapterIII/StablePersist.lean) では、特異集合の上で滑らかな閉中心を順にブローアップします。一つの列が S の各コンパクト部分集合の近くで有限段階で安定し、特異集合の逆像が単純正規交差になれば、大域的な解消が得られます。各段階で列をどう延長すればよいかは[判定条件](STATIONARY.ja.md)と[用例](../Examples/ResolutionStages.lean)を参照してください。この条件をすべての被約複素空間に課すことはできません。

**超曲面の特別な場合**　S がコンパクトで、S 全体を含む一つの開近傍が複素多様体の超曲面として閉埋め込みできれば、[`Marked.hypersurface_near_2_72`](../ANNS/ChapterIII/MarkedHypersurfaceDropResolution.lean) によって有限列で解消できます。特異点の孤立性は不要です。

**正規交差の場合の段数**　[`Parallel.unlabelled_2_72`](../ANNS/ChapterIII/ParallelLocalModel.lean) が与える固有改変は正則部分上で同型で、特異集合の全逆像は単純正規交差です。各相対コンパクト開集合の上で非自明な段は有限個です。各点を通る枝が高々 n+1 本なら [`bounded_2_72`](../ANNS/ChapterIII/LocalCrossingResolution.lean#L81) で、次元が高々 n なら [`dimension_2_72`](../ANNS/ChapterIII/LocalCrossingConstant.lean#L102) で、全体を高々 n 段で解消できます。

| ANNS | Lean | 解説 |
| --- | --- | --- |
| III.2.71 | [Giraud の補題と局所最大接触超曲面](../Examples/MarkedContactTheorem.lean) | [解説](MARKED_CONTACT_THEOREM.ja.md) |
| III.2.71 | [制御変換と許容中心の判定](../Examples/MarkedTransform.lean) | [解説](MARKED_TRANSFORM.ja.md) |
| III.2.72 | [特異集合がコンパクトな場合](../Examples/SamuelCompactResolution.lean) · [旧入力への反例](../Examples/NaturalTowerCounterexample.lean) | [適用範囲](RESOLUTION.ja.md) |
| III.2.72 | [正規交差空間の解消と指定集合の近傍での解消](../Examples/ParallelResolution.lean) | [解説](PARALLEL_RESOLUTION.ja.md) |
| III.2.72 | [枝数または次元による段数の上界](../Examples/LocalBranchResolution.lean) | [解説](LOCAL_BRANCH_RESOLUTION.ja.md) |
| III.2.72 | [特異集合の開近傍から全体への有限解消の延長](../Examples/NeighborhoodResolution.lean) | [解説](NEIGHBORHOOD_RESOLUTION.ja.md) |
| III.2.71 | [座標単項式による主化と式 (168)](../Examples/MonomialSeparation.lean) | [解説](MONOMIAL_SEPARATION.ja.md) |
| III.2.72 | [局所有限生成イデアルの普遍ブローアップ](../ANNS/ChapterIII/BlowupGluingExistence.lean#L31) | [解説](UNIVERSAL_BLOWUP.ja.md) |
| III.2.71 | [台が滑らかで重複度の局所条件を満たすイデアルの一段主化](../ANNS/ChapterIII/CenterIdealResult.lean#L51) | [解説](SMOOTH_CENTER_GEOMETRY.ja.md) |
| III.2.100 | [正閉カレントの特異解析集合への制限](../ANNS/ChapterIII/RegularLocusWedge.lean#L89) | [解説](INDUCED_RESTRICTION.ja.md) |
| III.2.71 | [曲面上の主化と式 (168)](../ANNS/ChapterIII/SurfaceLogResolution.lean#L38) | [解説](SURFACE_RESOLUTION.ja.md) |
| III.2.72 | [被約曲線の正規化を点ブローアップに分解](../ANNS/ChapterIII/CurveTowerResolution.lean#L48) | [解説](CURVE_RESOLUTION_TOWER.ja.md) |
| III.2.96 | [積分カレントの閉性と一意性](../Examples/RegularStokesTheorem.lean) | [解説](REGULAR_STOKES_THEOREM.ja.md) |
| III.2.98 | [Weil 因子の積分カレント](../Examples/RegularWeilCurrent.lean) | [解説](REGULAR_WEIL_CURRENT.ja.md) |
| III.2.99 | [Lelong–Poincaré 公式](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70) | [解説](LELONG_POINCARE.ja.md) |
| III.2.103 | [任意次元での Siu 分解](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) | [解説](SIU_ANALYTICITY.ja.md) |
| III.2.139 | [因子の積分カレントと第一 Chern 類](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L54) | [解説](DIVISOR_METRICS.ja.md) |
| III.2.71–72 | [滑らかな曲線の主化と被約曲線の正規化](../Examples/CurvePrincipalization.lean) | [解説](CURVE_PRINCIPALIZATION.ja.md) |
| III.2.176–179 | [普遍被覆による分類と開 Riemann 面の関数論](../Examples/OpenRiemannSurfaces.lean) | [解説](OPEN_RIEMANN_SURFACES.ja.md) |
| III.2.176, 178 | [Koebe の一意化と種数による普遍被覆の分類](../Examples/Uniformization.lean) | [解説](UNIFORMIZATION.ja.md) |
| III.2.176 | [平面領域の Riemann 写像定理](../Examples/RiemannMapping.lean) | [解説](RIEMANN_MAPPING.ja.md) |
| III.2.88 | [複素空間上の Fornæss–Narasimhan の円板判定](../Examples/FornaessNarasimhan.lean) | [解説](FORNAESS_NARASIMHAN.ja.md) |
| III.2.57 / (164) | [Łojasiewicz の勾配不等式](../Examples/GradientWithoutResolution.lean) | [解説](GRADIENT_WITHOUT_RESOLUTION.ja.md) |
| III.2.96 / (172) | [正則部分上の積分](../Examples/RegularIntegration.lean) | [解説](REGULAR_INTEGRATION.ja.md) |
| (202), (203) | [交点数と整数係数カップ積](../Examples/IntegralIntersectionNumbers.lean) | [解説](INTEGRAL_INTERSECTION_NUMBERS.ja.md) |
| III.2.132 | [非コンパクトな場合の Serre 双対性](../Examples/SerreDualityNoncompact.lean) | [解説](SERRE_DUALITY_NONCOMPACT.ja.md) |
| III.Ex.3, III.2.53 | [平面曲線の次数、随伴公式、種数](../Examples/SmoothPlaneCurves.lean) | [解説](SMOOTH_PLANE_CURVES.ja.md) |
| III.2.113, 135 | [Hörmander 評価と Nadel 消滅](../Examples/MetricSmoothApproximation.lean) | [解説](METRIC_SMOOTH_APPROXIMATION.ja.md) |
| III.2.103 | [Lelong 数の上位集合の解析性と Siu 分解](../Examples/SiuAnalyticity.lean) | [解説](SIU_ANALYTICITY.ja.md) |
| III.2.202 | [トロイダル群とテータ因子](../Examples/ToroidalGroups.lean) | [解説](TOROIDAL_GROUPS.ja.md) |
| III.2.132 | [Serre 双対性と強位相](../Examples/SerreDualTopology.lean) | [解説](SERRE_DUAL_TOPOLOGY.ja.md) |
| III.2.161 / (218) | [Čech と Dolbeault の商位相](../Examples/CountableLerayTopology.lean) | [解説](COUNTABLE_LERAY_TOPOLOGY.ja.md) |
| III.2.176–178 | [コンパクトな場合の一意化、正値性と射影埋め込み](../Examples/CurvePositivity.lean) | [解説](CURVE_POSITIVITY.ja.md) |
| III.2.178 | [種数 1 と楕円曲線](../Examples/CurveElliptic.lean) | [指数公式](#curve-index) · [解説](CURVE_ELLIPTIC.ja.md) |
| III.2.179 | [極を許す集合を指定した Runge 近似](../Examples/RungeCurves.lean) | [解説](RUNGE_CURVES.ja.md) |
| III.2.196 | [因子補集合の排出関数と Lefschetz 写像](../Examples/OhsawaLefschetz.lean) | [解説](OHSAWA_LEFSCHETZ.ja.md) |
| III.Ex.1 | [正則な持ち上げを貼り合わせられない例](../Examples/EhresmannObstruction.lean) | [解説](EHRESMANN_OBSTRUCTION.ja.md) |

**III.2.132**　第二可算な純 n 次元の Hausdorff 複素多様体と正則ベクトル束に対して、二つの連続全射と六条件の同値を示します。`theorem_2_132_manifold` は最上次数も扱い、計量や排出の選択を利用者に求めません。

**章末問題 III.3**　正次数 d の被約な非特異射影平面曲線は連結です。標準束を O(d−3) の制限と同一視し、種数 (d−1)(d−2)/2 を計算します。III.2.53 の Fermat 三次曲線の種数は 1 です。

**III.2.202**　無理数 θ と ‖a‖ > 1 に対し、懸垂 Mθ 上の全ての正則直線束がテータ因子で表示できることと条件 (233) の同値を示します。ここでの番号は交点理論の式 (202) とは別です。

**一意化と種数**

- **III.2.176**　単連結な Riemann 面は射影直線、複素平面、単位円板のいずれかと双正則です。非コンパクトな場合には単純極をもつ有理型関数を構成し、単射性を示したうえで [Riemann 写像定理](RIEMANN_MAPPING.ja.md)を適用します。
- **III.2.178**　コンパクト Riemann 面の種数が 0、1、1 より大きい場合を、それぞれ普遍被覆が射影直線、複素平面、単位円板と双正則であることによって特徴付けます。円板の場合の両方向には `Uniformization.lemma_2_178_disk` を使えます。
- **III.2.176–179 周辺**　[普遍被覆による分類と開 Riemann 面の関数論](OPEN_RIEMANN_SURFACES.ja.md)では、普遍被覆が複素平面の場合の分類、開 Riemann 面上の正則直線束と整数係数の第2コホモロジーの対応、Mittag–Leffler の定理を扱います。平面上での Weierstrass の零点定理と Runge の近似定理も使えます。

[`CurveTypes.classification`](../ANNS/ChapterIII/CurveUniformizationCriterion.lean) では、**正準束の次数公式 (219) を使わずに**三つの同値を示しています。$X$ の単連結な被覆を与えると、被覆空間には $X$ の複素構造が持ち上がります。さらに $X$ 自身が、種数 $0$ なら射影直線、種数 $1$ なら楕円曲線と双正則であることも分かります。[用例](../Examples/CurveUniformizationCriterion.lean)

```lean
import ANNS.ChapterIII.CurveUniformizationCriterion

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.classification
```

<a id="curve-metrics"></a>
## III.2.177　曲線上の正準束と正の計量

コンパクト連結 Riemann 面 $X$ の被覆と、その被覆空間から単位円板への双正則同型を与えます。[`positive_original`](../ANNS/ChapterIII/PoincareOriginalCanonical.lean) は円板の Poincaré 計量から、元の座標系で定義した正準束 $K_X$ に正の計量を構成します。[`disk_reference`](../ANNS/ChapterIII/PoincareCurveDegree.lean) はこの正値性と $\deg K_X=2g-2>0$ を一緒に返します。[用例](../Examples/PoincareCurvePositivity.lean)

射影直線、楕円曲線の平面三次曲線モデル、円板被覆の各場合に、次数 $d>0$ の直線束の曲率を基準の曲率の $d$ 倍、$d/3$ 倍、$d/(2g-2)$ 倍にする[用例](../Examples/CurveKodairaSystems.lean)があります。これらの計算には各モデルの同定を与えます。[正次数の判定と射影性](../ANNS/ChapterIII/CurveKodairaSystems.lean)の一般形には一意化の入力は不要です。

$X$ だけを出発点にできるのが [`common_reference`](../ANNS/ChapterIII/CurveModelProjectivity.lean) です。一意化により、種数 $0$ では射影直線の超平面束、種数 $1$ では平面三次曲線の超平面束を $X$ に引き戻し、種数 $g>1$ では正準束を取ります。これらはそれぞれ次数 $1,3,2g-2$ の正の直線束で、その冪から射影埋め込みが得られます。[`via_uniformization`](../Examples/CurveModelProjectivity.lean) は、$X$ 上の正則直線束が正の計量をもつことと次数が正であることの同値も与えます。

```lean
import ANNS.ChapterIII.PoincareCurveDegree
import ANNS.ChapterIII.CurveModelProjectivity

#check ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_reference
#check ANNS.ChapterIII.ComplexGeometry.CurveUniformization.common_reference
#check ANNS.ChapterIII.ComplexGeometry.CurveUniformization.via_uniformization
```

<a id="curve-index"></a>
## III.2.178　正則1形式の零点と指数和

種数 $g$ のコンパクト連結 Riemann 面 $X$ 上で、非零の正則1形式 $\eta$ と接束の滑らかな Hermitian 計量を与えます。[`canonical_index_formula`](../ANNS/ChapterIII/CanonicalIndexFormula.lean) は $\eta$ の計量双対から実ベクトル場 $V$ を作ります。$V$ の零点は $\eta$ の零点と一致し、位数 $m$ の零点では[局所指数が $-m$](../Examples/TangentMetricOrder.lean) になります。これを足し合わせると

$$
\sum_{x \in Z(\eta)} \operatorname{ind}_x(V)
= -\sum_{x \in Z(\eta)} \operatorname{ord}_x(\eta)
= -\deg K_X = 2-2g.
$$

となります。$-\deg K_X$ までは[零因子の次数](../Examples/CurveCoordinateSum.lean)から導き、最後の等号には正準束の次数の公式 (219) を使います。一般の Poincaré–Hopf 定理は使いません。$g>1$ なら [`higher_genus`](../Examples/CanonicalIndexFormula.lean) が1形式と計量の存在に加え、$V$ が零点を持つことも示します。

```lean
import ANNS.ChapterIII.CanonicalIndexFormula

open ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

#check canonical_index_formula
#check higher_genus
```

具体的な計算には、[複素トーラスへの $dz$ の降下](../Examples/EllipticTypeDegree.lean)と[射影直線上のベクトル場 $\partial/\partial z$](../Examples/SphereCanonicalDegree.lean)の用例があります。前者では $\deg K_X=0$ を得ます。後者では無限遠点に位数2の零点があることから、接束の次数が $2$、正準束の次数が $-2$ と分かります。

<a id="local-dynamics"></a>

## §3 の抜粋　正則写像の局所力学系

30項目のうち、25件は Lean 検証済み、3件は定義です。残る2件はともに Remark です。[III.3.6](#circle-conjugacy) は実解析的な場合を収録し、滑らかな場合は未収録です。[III.3.25](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=598) は原典参照のみです。

| 番号 | 形式化の範囲 |
|---|---|
| [III.3.1](../ANNS/ChapterIII/CircleConvergents.lean)–[2](../ANNS/ChapterIII/CircleRotationHomeomorph.lean) | 連分数と最良近似、円周同相写像の持ち上げ、回転数を扱います。 |
| [III.3.3](../ANNS/ChapterIII/CircleDenjoy.lean)–[4](../ANNS/ChapterIII/CircleErgodic.lean) | 回転数が無理数で向きを保つ C² 級円周微分同相写像について、Denjoy の共役、収束分数の分母に沿った一様回帰、Lebesgue 測度類に関するエルゴード性が得られます。 |
| [III.3.5](#circle-conjugacy) | 向きを保つ実解析的な円周微分同相写像の回転数が実二次無理数なら、回転に実解析的に共役です。 |
| [III.3.6](#circle-conjugacy)（部分） | 回転数が Diophantine 条件を満たす場合にも実解析的な共役が得られ、共役から (248) の不変曲線が得られます。滑らかな場合の共役の存在は未収録です。 |
| [III.3.7](../ANNSUedaBridge/DynamicsMultiplier.lean)–[8](../ANNSUedaBridge/DynamicsBoettcher.lean) | 固定点の分類と超吸引固定点の Böttcher 座標を扱います。許される微分係数を一つ指定するごとに座標の芽が一意に決まります。 |
| [III.3.9](../ANNSUeda/Suspension/Koenigs.lean#L36) | $h(w)=\sin w$ により $3w-4w^3$ と3倍写像は原点の近くで共役です。関数等式は複素平面全体で成り立ちます。 |
| [III.3.10(i)](../ANNSUeda/Suspension/Koenigs.lean#L26)・[(ii)](../ANNSUedaBridge/DynamicsSiegel.lean) | 乗数が零でなく単位円周上にない場合の Kœnigs の線形化と、Diophantine 条件を満たす回転の場合の Siegel の線形化です。(ii) には [II.1.1 の優収束定理](../Examples/Siegel.lean)を使います。 |
| [III.3.11](#herman-global) | 無理回転数を固定し、所定の範囲の全写像が解析的に線形化できるための必要十分条件を与えます。局所では Brjuno 条件、大域では Herman 条件です。 |
| [III.3.12](#brjuno-yoccoz) | 無理数 $\theta$ に対し、Brjuno 条件 (255) は二次式の線形化可能性と同値で、同じ乗数をもつすべての正則な芽の線形化可能性とも同値です。 |
| [III.3.13](../ANNSUedaBridge/HermanIdentification.lean) | [(i) Newton 法](#newton-siegel)で III.3.10(ii) を示します。(ii) の [`remark_3_13_ii`](../ANNSUedaBridge/QuadraticTransfer.lean) は二次式の線形化から指定した芽の線形化を導きます。(iii) の $\lvert 1-\mu^n\rvert\ge c n^{-2}$（$c>0$）のもとで、縮小写像を用いた Herman の証明を扱います。 |
| [III.3.14](../ANNSUedaBridge/SmallCyclesCremer.lean#L59) | 原点を固定する次数 $d\ge2$ のモニック多項式で、乗数が無理回転であり、ある $A>1$ で (256) を満たすとします。最小周期が無限大に発散し、軌道全体が原点に近づく周期軌道列が存在し、芽は正則に線形化できません。[正規化した形式的線形化](#cremer-series)の収束半径は零です。 |
| [III.3.15](../ANNSUedaBridge/SmallCyclesBaire.lean#L63) | 上記の $d,A$ を固定すると、(256) を満たす無理回転角は非可算な稠密 $G_\delta$ 集合をなし、[測度は零](#cremer-series)です。 |
| [III.3.16](../ANNS/ChapterIII/MobiusInvolution.lean)–[17](../ANNS/ChapterIII/PerezCompactum.lean) | 位数2の Möbius 変換の線形化、許容領域と Siegel コンパクト集合の定義です。 |
| [III.3.18](#siegel-compacta) | Pérez-Marco の定理により、任意の回転角と許容領域に対し、その境界に接する不変な Siegel コンパクト集合を得ます。 |
| [III.3.19](../ANNS/ChapterIII/PerezHausdorff.lean)–[21](../ANNS/ChapterIII/PerezExteriorEstimates.lean) | Hausdorff 極限と穴を埋める操作での不変性を扱います。外部一様化を与えると、[外部円周写像](../ANNS/ChapterIII/PerezRotationDynamics.lean)は円周を越えて正則に延長でき、外側の円環で三つの評価が得られます。 |
| [III.3.22](../ANNS/ChapterIII/PerezAreaTheorem.lean) | (263) の外部写像について (264) の評価をすべて得ます。Grönwall の面積定理の証明と[奇単葉関数の構成](../ANNS/ChapterIII/PerezOddBounds.lean)を含みます。[外部写像の上界](../ANNS/ChapterIII/PerezLaurentUpper.lean)と[正規化した円板上の単射正則写像](../ANNS/ChapterIII/PerezOmitted.lean)も参照できます。 |
| [III.3.23](#exterior-convergence) | 正規化した外部写像と逆写像の局所一様収束を無限遠まで示します。外部座標に移した写像は単位円をまたいで正則に延長でき、そこでの局所一様収束と回転数の収束が得られます。 |
| [III.3.24](#siegel-compacta) | 回転数が実二次無理数のとき、許容領域内の Siegel 円板で、その閉包が領域の境界に接するものを構成します。 |
| [III.3.26](../ANNS/ChapterIII/PerezLinearization.lean) | 無理回転の芽と Siegel コンパクト集合を与えると、線形化可能性と原点がその内点であることが同値です。 |
| [III.3.27](#siegel-compacta) | 回転角が無理数のとき、III.3.18 の証明で構成した各 $K$ の周期点は原点だけです。 |
| [III.3.28](../ANNS/ChapterIII/PerezAngleLimits.lean)–[29](../ANNS/ChapterIII/PerezRotationLimits.lean) | ほとんどすべての角度で角極限が存在します。境界値で定めた外部調和測度の台が境界全体に一致します。 |
| [III.3.30](#siegel-compacta) | 回転角が無理数のとき、III.3.18 の証明で構成した各 $K$ について、両側軌道が $\partial K$ で稠密な点の集合は、$\partial K$ の稠密な $G_\delta$ 集合で、外部調和測度は 1 です。 |

<a id="siegel-compacta"></a>

### III.3.18、24、27、30　Siegel コンパクト集合とその上の力学系

$f$ は原点を固定し、$f'(0)=e^{2\pi i\theta}$ とします。[許容領域](../ANNS/ChapterIII/PerezCompactum.lean) $U$ は原点を含む有界 Jordan 領域で、その閉包の近傍で $f$ と指定した逆写像の枝がともに正則なものです。[III.3.18](../ANNSUedaBridge/PerezInvariantCompactum.lean) により、補集合が連結な連結コンパクト集合 $K$ で、次を満たすものが存在します。

$$
0\in K\subseteq\overline U,\qquad K\cap\partial U\ne\varnothing,\qquad f(K)=K=f^{-1}(K).
$$

ここで $f^{-1}$ は指定した逆写像の枝です。$\theta$ は有理数でもかまいません。[Lean の用例](../Examples/PerezContact.lean)では、境界接触の定理を利用者が別途与えずに適用できます。

$\theta$ が実二次無理数のとき、[III.3.24](../ANNSUedaBridge/PerezBoundaryContact.lean) は $U$ 内の Siegel 円板で、その閉包が $\partial U$ に接するものを与えます。この閉包の有界な穴を埋めると Siegel コンパクト集合が得られます。式 (265) で外部回転数を $\theta$ と比較するには、線形化座標で半径の小さい閉円板を取り、[III.3.23(ii)](#exterior-convergence) で極限に移ります。

III.3.18 の証明では、[実二次無理数で回転角を近似](../ANNS/ChapterIII/PerezApproximation.lean)し、対応するコンパクト集合列の部分列を Hausdorff 距離で収束させます。極限集合の穴を埋めたものが $K$ です。`compactum_with_disc_limit` は [この構成](../ANNSUedaBridge/PerezConstructedCompactum.lean)による $K$ とともに、そのような近似列の存在を表す [`DiscLimit f U θ K`](../ANNSUedaBridge/PerezDiscLimitOrbits.lean) を返します。

**どの $K$ に適用できるか**　原文の [III.3.27](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=600) と [III.3.30](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=602) は、ともに **III.3.18 の証明で構成した各 $K$** が対象です。適用には $\theta$ の無理性が必要です。以前の案内では、任意に指定した Siegel コンパクト集合への拡張を III.3.30 の残課題としていました。この拡張は原文の範囲外です。

近似列の各項での式 (265) から極限に移ると、外部回転数が $\theta$ と法 1 で一致するという[式 (266)](../ANNSUedaBridge/PerezComparison266.lean) が得られます。`DiscLimit.external_angle` がこの比較を証明するので、次の定理に式 (266) を入力する必要はありません。

- [`proposition_3_27`](../ANNSUedaBridge/PerezOnlyPeriodic.lean) は、正の整数 $q$ に対して $f^q(x)=x$ となる $x\in K$ 全体が $\{0\}$ であることを示します。
- [`theorem_3_30`](../ANNSUedaBridge/PerezDenseBoundary.lean) は、$\partial K$ 上で両側軌道が稠密な点の集合が稠密な $G_\delta$ 集合であり、外部調和測度が 1 であることを示します。外部等角写像と、正規化円周測度に関してほとんど至る所で定まる角境界値の代表は任意に選べます。[`ExternalAngle.in_chart`](../ANNSUedaBridge/PerezAngleTransport.lean) が、選んだ外部座標に回転数の比較を移します。

[三つの用例](../Examples/PerezBoundaryDynamics.lean)のうち、最初の二つは各定理を個別に使います。三つ目は許容領域と乗数の条件、$\theta$ の無理性から `dense_compactum` で $K$ を構成し、同じ $K$ で両方の結論を得ます。

```lean
import ANNSUedaBridge.PerezInvariantCompactum
import ANNSUedaBridge.PerezBoundaryContact
import ANNSUedaBridge.PerezOnlyPeriodic
import ANNSUedaBridge.PerezDenseBoundary

#check ANNS.ChapterIII.Dynamics.Perez.theorem_3_18
#check ANNS.ChapterIII.Dynamics.Perez.proposition_3_24
#check ANNS.ChapterIII.Dynamics.Perez.proposition_3_27
#check ANNS.ChapterIII.Dynamics.Perez.theorem_3_30
```

**外部写像にどの評価を使えるか**　(263) の外部写像 $h$ について $0\in K\subseteq\overline{B}(0,M)$ とします。首項の係数を $a$、その絶対値を $c=|a|$、[$z^{-m}$ の係数](../ANNS/ChapterIII/PerezOddLaurent.lean)を $b_m$ と書くと、`lemma_3_22` により次の級数の収束と各評価が得られます。

$$
\frac{\operatorname{diam} K}{4}\le c\le M,\qquad |b_0|\le 2c,\qquad \sum_{m=1}^{\infty} m |b_m|^2\le c^2.
$$

```lean
import ANNS.ChapterIII.PerezAreaTheorem

open ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

#check lemma_3_22
#check laurent_remainder
```

$|z|>1$ のとき、`laurent_remainder` は $|h(z)-az-b_0|\le M\sqrt{-\log(1-|z|^{-2})}$ を与えます。この評価を III.3.23(i) の証明に使います。

<a id="circle-conjugacy"></a>
### III.3.5–6　回転数の条件から共役定理を選ぶ

向きを保つ実解析的な円周微分同相写像 $f$ の回転数を $\theta$ とします。回転数は整数を法として指定します。[両方の定理](../ANNSUedaBridge/HermanCircleCases.lean)で、$f(k(z))=k(e^{2\pi i\theta}z)$ を満たす向きを保つ実解析的な共役写像 $k$ と、$k$ および $k^{-1}$ の正則延長を得られます。

- [III.3.5 の用例](../Examples/HermanCircleCases.lean)では、$\theta$ が無理数であることと、$\theta$ を根に持つ整数係数の二次多項式を与えます。第I章の結果から Diophantine 条件が従います。
- III.3.6 の実解析的な場合には、Diophantine 条件を直接与えます。これから Herman 条件が従い、[III.3.11](#herman-global) を適用できます。

```lean
import ANNSUedaBridge.HermanCircleCases

open ANNS.ChapterIII.Dynamics

#check theorem_3_5
#check remark_3_6_analytic
```

<a id="herman-global"></a>
### III.3.11　円周上の解析的共役の必要十分条件

1回転を1として回転数 $\theta$ を固定します。判定するのは、指定した範囲の**すべての写像**が回転 $R_\theta$ と解析的に共役になるかどうかです。個々の写像は算術条件が成り立たなくても線形化できる場合があり、回転 $R_\theta$ 自身がその例です。

- **局所**　$\theta$ を無理数とし、$r>0$ を固定します。[`LocalOnStrip θ r`](../ANNSUedaBridge/ExteriorAnalytic.lean) では、向きを保つ円周の自己同相写像を考え、平行移動数が $\theta$ のリフトを取ります。このリフトが帯 $\lvert\operatorname{Im}z\rvert<r$ に正則延長 $F$ をもつとします。帯全体で $\lvert F(z)-(z+\theta)\rvert<\varepsilon$ を満たす写像がすべて $R_\theta$ と解析的に共役になるような $\varepsilon>0$ が存在することと、[Brjuno 条件](../ANNSUedaBridge/HermanOptimalLocal.lean)が同値です。
- **大域**　任意の実数 $\theta$ に対し、[`GloballyLinearizable θ`](../ANNSUedaBridge/HermanGermCircle.lean) では回転からの近さを問いません。回転数が $\theta$（整数を法とする）である、向きを保つ実解析的な円周微分同相写像がすべて $R_\theta$ と解析的に共役になることと、[Herman 条件](../ANNSUedaBridge/HermanOptimalRational.lean)が同値です。条件を満たす写像に [`remark_3_11_global`](../ANNSUedaBridge/HermanGlobal.lean) を使うと、共役写像とその逆の正則延長も得られます。

[`remark_3_11_optimal`](../ANNSUedaBridge/HermanOptimal.lean) は二つの同値と、二つの真の包含 $\mathrm{Diophantine}\subsetneq\mathrm{Herman}\subsetneq\mathrm{Brjuno}$ をまとめた定理です。証明中で[繰り込みの逆操作を構成](../ANNSUedaBridge/HermanAxisConstruction.lean)しており、判定には `InverseStep` や `QuadraticCompacta` の入力は不要です。[用例](../Examples/HermanCriteria.lean)

```lean
import ANNSUedaBridge.HermanOptimal
import ANNSUedaBridge.WeldingLiftConclusion

open ANNS.ChapterIII.Dynamics

#check remark_3_11_local_iff
#check remark_3_11_global_class
#check remark_3_11_optimal
#check remark_3_11_smooth_rotation
```

**一つの回転数で局所と大域の違いを見る例**　[`remark_3_11_smooth_rotation`](../ANNSUedaBridge/WeldingLiftConclusion.lean) は Brjuno 条件を満たし Herman 条件を満たさない $\theta$ を与えます。任意の正の半幅で局所線形化が成り立つ一方、同じ回転数で、$R_\theta$ と滑らかに共役でも解析的には共役でない実解析的な円周微分同相写像が存在します。共役写像の逆も滑らかです。[この用例](../Examples/WeldingRotationClass.lean)と[絶対連続な共役をもたない別の例](../ANNSUedaBridge/SingularObstruction.lean)があります。[III.3.6](#circle-conjugacy) の滑らかな場合の一般定理は未収録です。

証明の途中で使える結果として、連分数の尾部に移る [`global_tail_iff`](../Examples/HermanTrace.lean)、[周期軌道による議論](../Examples/HermanCycle.lean)、[`ChartStep.inverse`](../Examples/HermanLeg.lean)があります。

<a id="newton-siegel"></a>
### III.3.13(i)　Newton 法による線形化

原点を固定する正則な芽の乗数が $e^{2\pi i\theta}$ で、$\theta$ が Diophantine 条件を満たすとき、[`remark_3_13_i`](../ANNSUedaBridge/NewtonSiegel.lean) は規格化された線形化の存在と芽としての一意性を与えます。座標を縮小して初期条件を満たし、各補正で定義域の縮小と誤差の二次評価を追います。[用例](../Examples/NewtonDisk.lean)

```lean
import ANNSUedaBridge.NewtonSiegel

#check ANNS.ChapterIII.Dynamics.remark_3_13_i
```

<a id="exterior-convergence"></a>

### III.3.23　外部写像の収束

**(i)**　コンパクト集合列 $K_n$ が $L$ に Hausdorff 収束するとします。各 $K_n$ は原点を含み、原点中心、半径 $M$ の閉円板内にあり、直径に共通の正の下界 $d$ があるとします。各 $K_n$ と、$L$ の有界な穴を埋めた集合について、無限遠での Laurent 展開の一次係数を正の実数に正規化した外部写像を与えます。

[`lemma_3_23_i`](../ANNS/ChapterIII/PerezNormalizedExterior.lean) は $\lvert z\rvert>1$ での全列の局所一様収束を示します。逆写像も、$L$ の穴を埋めた集合の補集合で局所一様収束します。無限遠では[逆数座標](../Examples/PerezNormalizedExterior.lean)で半径 $1/(M+1)$ の円板を共通に取れ、中心を含めて収束します。正規化を仮定しないときは、[`exterior_subsequence_onto`](../ANNS/ChapterIII/PerezExteriorOnto.lean) と [`exterior_inverse_locally_uniform`](../ANNS/ChapterIII/PerezInverseUniform.lean) を使って部分列を選び、その極限の像と有限点での逆写像の収束を確認できます。

**(ii)**　(i) の仮定のもと、穴を埋めた極限集合の共通の開近傍で、正則写像 $f_n$ が $f$ に局所一様収束するとします。$f$ は穴を埋めた極限集合をそれ自身の上に写し、十分大きい $n$ については $K_n$ がその近傍に含まれ、$f_n(K_n)=K_n$ とします。このとき、ある $r>1$ が取れ、十分大きい $n$ について外部座標での共役写像 $h_n^{-1}\circ f_n\circ h_n$ は単位円をまたぐ共通円環 $r^{-1}<\lvert z\rvert<r$ に正則に延長でき、その上で局所一様収束します。円周写像は一様収束し、回転数は $\mathbb R/\mathbb Z$ で収束します。

円周写像も併せて得るには [`common_annulus_exists`](../ANNSUedaBridge/PerezCommonContinuity.lean) を使います。円周上の力学系を表す写像をすでに与えている場合は、その写像に `lemma_3_23_ii` を適用できます。

```lean
import ANNSUedaBridge.PerezCommonContinuity

open ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

#check lemma_3_23_i
#check lemma_3_23_ii
#check common_annulus_exists
```

<a id="brjuno-yoccoz"></a>

### III.3.12　Brjuno–Yoccoz の判定

無理数 $\theta$ に対し、[`Quadratic.brjuno_yoccoz`](../ANNSUedaBridge/BrjunoYoccoz.lean) は二次式 $z \mapsto e^{2\pi i\theta}z + z^2$ が原点で正則に線形化可能であることと、Brjuno 級数 $\sum_n \log(q_{n+1})/q_n$ の収束が同値であることを示します。$q_n$ は連分数の近似分数の分母です。`brjuno_iff_all` は同じ級数の収束と、原点を固定し同じ乗数をもつすべての正則な芽が線形化可能であることの同値を与えます。

```lean
import ANNSUedaBridge.BrjunoYoccoz

open ANNS.ChapterIII.Dynamics

example {θ : ℝ} (h : Irrational θ) :
    Quadratic.Linearizable θ ↔ IsBrjuno θ :=
  Quadratic.brjuno_yoccoz h

#check remark_3_12_unconditional
#check brjuno_iff_all
```

必要性の証明では、二次式の線形化から[初期半径](../ANNSUedaBridge/CollarInitial.lean)を得て、繰り込みを繰り返して [Gauss 写像に沿う級数](../ANNSUedaBridge/GaussSeries.lean)の収束を示し、[各項の比較](../ANNSUedaBridge/GaussBrjuno.lean)で (255) を導きます。従来の [`remark_3_12`](../ANNSUedaBridge/QuadraticCriterion.lean) を使っていた箇所では、`remark_3_12_unconditional h` に無理性の証明 `h` だけを渡せます。従来の追加入力 `Quadratic.FiniteEstimate θ` 自体の証明は含みません。

逆繰り込みの準備として、[`straighten_cylinder`](../ANNSUedaBridge/CylinderStraightening.lean) は周期 $A>0$、二つの係数に `Source A M`、$M\le 1/16$ を仮定して、周期移動と両立する同相写像を構成し、正則座標の性質を示します。$A\ge 1$ のとき、[`Window.reconstruction`](../ANNSUedaBridge/CylinderFourier.lean) は幅 1 の窓関数を基本区間上で Fourier 級数から復元します。[`Profile.patch`](../ANNSUedaBridge/CylinderKernel.lean) と [`Patch.source`](../ANNSUedaBridge/CylinderPeriodization.lean) から、窓関数を掛けて周期化した係数の評価が得られます。

<a id="cremer-series"></a>
### III.3.14–15　線形化級数の発散と回転数の集合

原点を固定する次数 $d\ge 2$ のモニック多項式 $P$ の乗数を $e^{2\pi i\theta}$ とします。$\theta$ が無理数で、ある $A>1$ について (256) を満たすとき、[`proposition_3_14_formal`](../ANNSUedaBridge/CremerFormalConclusion.lean) は一次係数が1の形式的線形化の存在と一意性を与えます。この級数と形式的逆級数の収束半径はともに零です。どの非零点でも、[線形化級数の一般項](../Examples/CremerFormal.lean)は零に収束しません。

$d,A$ を固定すると、(256) を満たす無理回転角の集合は $\mathbb R/\mathbb Z$ の稠密な $G_\delta$ 集合で、Haar 測度は零です。[`proposition_3_15_measure`](../ANNSUedaBridge/CremerMeasure.lean) で同じ集合に対する両方の結論が得られます。[用例](../Examples/CremerMeasure.lean)

```lean
import ANNSUedaBridge.CremerFormalConclusion
import ANNSUedaBridge.CremerMeasure

#check ANNS.ChapterIII.Dynamics.proposition_3_14_formal
#check ANNS.ChapterIII.Dynamics.CremerMeasure.proposition_3_15_measure
```

### 花弁と Abel 座標

III.3.16 直後の議論には [`ANNSUedaBridge.AbelBasin`](../ANNSUedaBridge/AbelBasin.lean) をインポートします。乗数の q 乗が 1 で、q 回反復が恒等芽と異なるとき、`equation_259` が放物型展開を与え、`equation_261` が任意に小さな近傍内に吸引・反発花弁と単射正則な Abel 座標を構成します。

[IV.7.4](../ANNSUedaBridge/FixedCremer.lean) では、固定した一組の $d,A$ で、線形モデルと形式同型でありながら正則管状近傍をもたない楕円曲線の懸垂を得ます。式 (309) のホロノミーや法束の同定から型の計算まで、[懸垂の案内](SUSPENSION.ja.md)で追えます。

## 交点数、延長と近似

```lean
import ANNS.ChapterIII

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_integral
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.integral198_eq
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.transverse_count
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.example_2_145
#check ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.lemma_2_146
#check ANNS.ChapterIII.Hartogs.Figure.example_2_147
#check ANNS.ChapterIII.Nemirovski.theorem_2_191
#check ANNS.ChapterIII.Ohsawa.Hartogs.theorem_2_192
#check ANNS.ChapterIII.Ohsawa.Hartogs.exercise_from_192
#check ANNS.ChapterIII.Ohsawa.theorem_2_194
#check ANNS.ChapterIII.Ohsawa.lemma_2_195
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.exercise_3_i_closed
```

**形式化の範囲**　III.2.142 は特異・可約な場合も含め、正規化による次数和と解消の選択に依存しないことを証明しています。(198) のカレント積分と正規化上の次数和の一致には、三角形分割の指定は不要です。(199) の周期による別表示では III.2.141 の向きのデータを指定します。章末問題 III.3(i) の随伴公式は [平面曲線の種数計算](SMOOTH_PLANE_CURVES.ja.md)にも使います。

**式 (202)・(203)**　[Picard 群の交点数](INTEGRAL_INTERSECTION_NUMBERS.ja.md)は対称な整数値多重線形写像です。正規化した曲率の積分と、通常の整数係数特異コホモロジーでの第一 Chern 類のカップ積を基本サイクルに評価した値を照合します。純次元のコンパクト Hausdorff 複素多様体では、`b : A.Pure n` から `triangulable_of_pure b` により、任意の開被覆に従属する[滑らかな向き付き分割](ASSUMPTIONS.md#smooth-oriented-triangulation)が得られます。具体的な分割があれば `formula_202_ordinary`、`formula_203_ordinary` に直接渡せます。

| ANNS | Lean | 解説 |
| --- | --- | --- |
| III.2.141–144 | [次数と曲率の実積分](../Examples/CurveGeometricIntersection.lean) | [解説](CURVE_GEOMETRIC_INTERSECTION.ja.md) |
| III.2.142 | [正規化と解消の選択によらない交点数](../Examples/CurveResolutionComparison.lean) | [解説](CURVE_RESOLUTION_COMPARISON.ja.md) |
| III.2.143–144 | [重複度を含む横断交点の計数](../Examples/SurfaceIntersections.lean) | [解説](SURFACE_INTERSECTIONS.ja.md) |
| III.2.145 / III.Ex.3(i) | [正則法線束と随伴公式](../Examples/SurfaceAdjunction.lean) | [解説](SURFACE_ADJUNCTION.ja.md) |
| III.2.146 | [因子のカレントとコンパクト台](../Examples/CompactDivisorPairing.lean) | [解説](COMPACT_DIVISOR_PAIRING.ja.md) |
| III.2.147 | [Hartogs 図形と球への延長](../Examples/HartogsExtension.lean) | [解説](HARTOGS_EXTENSION.ja.md) |
| III.2.191 | [Levi 平坦境界と Nemirovski の定理](../Examples/NemirovskiBoundaryTheorem.lean) | [解説](NEMIROVSKI.ja.md) |
| III.2.192 | [大沢の Hartogs 型延長定理](../Examples/OhsawaHartogsTheorem.lean) | [解説](OHSAWA_HARTOGS_THEOREM.ja.md) |
| III.2.193 | [有界な重みと最高次数での評価](../Examples/OhsawaHartogsEstimates.lean) | [解説](OHSAWA_HARTOGS_ESTIMATES.ja.md) |
| III.2.194 | [大沢の Runge 型近似定理](../Examples/OhsawaRungeTheorem.lean) | [解説](OHSAWA_RUNGE.ja.md) |
| III.2.195 | [完備 Kähler 多様体上の重み付き L² 評価](../Examples/OhsawaEstimate.lean) | [解説](OHSAWA_ESTIMATE.ja.md) |

## 小平の埋め込み定理と直線束のコホモロジー

```lean
import ANNS.ChapterIII

#check ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.theorem_2_136
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135
#check ANNS.ChapterIII.UedaEstimate.Bundle.uniform_unique
#check ANNS.ChapterIII.FiberExpansion.Line.classification
#check ANNS.ChapterIII.FiberExpansion.Line.coeff_criterion
#check ANNS.ChapterIII.FiberExpansion.Line.asymptotic
#check ANNS.ChapterIII.FiberExpansion.Line.intermediate
#check ANNS.ChapterIII.FiberExpansion.Line.equation_246
```

**小平の埋め込み定理**　[III.2.136](KODAIRA_EMBEDDING.ja.md) の `theorem_2_136` は、コンパクト Hausdorff 複素多様体上の直線束が正であることと、十分大きいすべての冪が非常に豊富であることの同値です。`embedding_iff` では、ある一つの正の冪の切断が正則埋め込みを与えることと比較できます。逆向きの `kodaira_converse` は正則はめ込みを仮定すれば使えます。

**Nadel の定理**　III.2.134 の連接性と III.2.135 の消滅はいずれも、利用者が正則化の存在を仮定せずに使えます。後者の `MetricRegularization.nadel` は、III.2.113 と共通の[正則化](METRIC_SMOOTH_APPROXIMATION.ja.md)を構成し、乗数イデアルを含む層の全正次数の消滅を示します。

**直線束上のコホモロジー**　[III.2.205](FLAT_FIBER_FUNCTIONS.ja.md) の `classification` は全空間、零切断を除いた空間、円板束、穿孔円板束の正則関数を扱います。[III.2.206](FLAT_FIBER_VANISHING.ja.md) では指定した被覆で Čech 代表を持つ H¹ の類を取ります。円板束と穿孔円板束では `class_disc` が 0 < s ≤ αr で制限の消滅を判定し、[原文の用例](../Examples/FlatFiberVanishing.lean)は 0 < s < αr に適用します。

[III.2.206–208](FLAT_FIBER_LIMITS.ja.md) の `coeff_criterion` は、原文の座標被覆で Leray 性が成り立つため、任意の H¹ の類に使えます。有限良被覆の表示で、α = 0 の `asymptotic` はどの半径に縮めても消えない類を与えます。0 < α < 1 の `intermediate` の例は s ≤ αr でちょうど消えます。それぞれの類が消えない範囲では H¹ が非 Hausdorff で無限次元になることも含みます。

[III.2.209 の式 (246)](FLAT_FIBER_TENSOR.ja.md) は、楕円曲線上で有限位数のときに `equation_246` で使えます。基底の H¹ と冪座標の正則関数のテンソル積を、引き戻しと積で全空間上の H¹ に送る位相線形同型です。`equation_246_restrict` と `equation_246_symm_restrict` が両方向の制限との可換性を与えます。具体的な格子からは `lattice_product` が使えます。

| III.2 | Lean の用例 | 解説 |
| --- | --- | --- |
| 121–122, 166, 173–174 | [Fréchet 位相、Čech の縮小判定と有限性](../Examples/CoherentTopology.lean) | [解説](COHERENT_TOPOLOGY.ja.md) |
| 127–129 | [曲線・射影空間の Hodge 数と Hopf 曲面](../Examples/HodgeExamples.lean) | [解説](HODGE_EXAMPLES.ja.md) |
| 130 | [ユニタリ平坦構造の一意性](../Examples/FlatLineUniqueness.lean) | [解説](FLAT_LINE_UNIQUENESS.ja.md) |
| 131 | [平坦性と実第一 Chern 類](../Examples/FlatLineCriterion.lean) | [解説](FLAT_LINE_CRITERION.ja.md) |
| 132 | [台を指定した Serre 双対](../Examples/SerreWithSupports.lean) | [解説](SERRE_WITH_SUPPORTS.ja.md) |
| 133 | [乗数イデアル](../Examples/MultiplierIdeals.lean) | [解説](MULTIPLIER_IDEALS.ja.md) |
| 134 | [Nadel の連接性定理](../Examples/NadelCoherence.lean) | [解説](NADEL_COHERENCE.ja.md) |
| 134 | [複素多様体上の連接性](../Examples/NadelManifold.lean) | [解説](NADEL_MANIFOLD.ja.md) |
| 135 | [Nadel の消滅定理](../Examples/NadelTheorem.lean) | [解説](NADEL_VANISHING.ja.md) |
| 136 | [式 (191) のジェット補間と二点での補間](../Examples/KodairaInterpolation.lean) | [解説](KODAIRA_INTERPOLATION.ja.md) |
| 136 | [十分高い冪での一様補間](../Examples/KodairaUniformInterpolation.lean) | [解説](KODAIRA_UNIFORM_INTERPOLATION.ja.md) |
| 136 | [小平の埋め込み定理と逆向き](../Examples/KodairaEmbedding.lean) | [解説](KODAIRA_EMBEDDING.ja.md) |
| 137 | [指数完全列と Pic⁰](../Examples/PicardExponential.lean) | [解説](PICARD_EXPONENTIAL.ja.md) |
| 138 | [コンパクト Kähler 多様体の Picard トーラス](../Examples/PicardTorus.lean) | [解説](PICARD_TORUS.ja.md) |
| 139–140 | [因子カレントと特異計量](../Examples/DivisorMetrics.lean) | [解説](DIVISOR_METRICS.ja.md) |
| 141 | [コンパクト Riemann 面の次数写像](../Examples/CurveDegree.lean) | [解説](CURVE_DEGREE.ja.md) |
| 148–149 | [境界の Levi 形式と解析円板](../Examples/LeviBoundaryDiscs.lean) | [解説](LEVI_BOUNDARY_DISCS.ja.md) |
| 150–154 | [q 凸性と完備性](../Examples/QConvexSpaces.lean) | [解説](Q_CONVEX_SPACES.ja.md) |
| 181–183, 187–188 | [正則凸性と簡約](../Examples/ConvexSpaces.lean) | [解説](CONVEX_SPACES.ja.md) |
| 155–157, 165 | [Stein 空間と Cartan の定理 A・B](../Examples/SteinVanishing.lean) | [解説](STEIN_VANISHING.ja.md) |
| 158–160, 175 | [強擬凸境界の拡大と有限性](../Examples/StrongBoundaries.lean) | [解説](STRONG_BOUNDARIES.ja.md) |
| 162 | [擬凸性と正則領域](../Examples/LeviEquivalences.lean) | [解説](LEVI_EQUIVALENCES.ja.md) |
| 167–172 | [正規化、Stein 分解、Remmert と Chow の定理](../Examples/NormalizationAndImages.lean) | [解説](NORMALIZATION_AND_IMAGES.ja.md) |
| 183–188 | [収縮、Grauert の判定法と Rossi の定理](../Examples/ExceptionalSets.lean) | [解説](EXCEPTIONAL_SETS.ja.md) |
| 189–190, 197 | [稠密な葉と Grauert の例](../Examples/LeviFlatExamples.lean) | [解説](LEVI_FLAT_EXAMPLES.ja.md) |
| 198–200 | [回転差分と Laurent 展開](../Examples/KazamaCalculations.lean) | [解説](KAZAMA_CALCULATIONS.ja.md) |
| 198–203 | [風間の定理と構造層コホモロジー](../Examples/KazamaComparison.lean) | [解説](KAZAMA_COMPARISON.ja.md) |
| 203 | [穿孔した懸垂空間のユニタリ平坦性](../Examples/PuncturedFlatness.lean) | [解説](PUNCTURED_FLATNESS.ja.md) |
| 204 | [上田の一様評価 (237)](../Examples/UedaEstimate.lean) | [解説](UEDA_ESTIMATE.ja.md) |
| 205 | [直線束の四つの領域での正則関数](../Examples/FlatFiberFunctions.lean) | [解説](FLAT_FIBER_FUNCTIONS.ja.md) |
| 206 | [Laurent 係数による消滅判定](../Examples/FlatFiberVanishing.lean) | [解説](FLAT_FIBER_VANISHING.ja.md) |
| 206–208 | [臨界半径と非 Hausdorff なコホモロジー](../Examples/FlatFiberLimits.lean) | [解説](FLAT_FIBER_LIMITS.ja.md) |
| 209 | [有限位数の係数と基底の H¹](../Examples/FlatFiberPeriods.lean) | [解説](FLAT_FIBER_PERIODS.ja.md) |
| 209 | [テンソル積表示 (246) と制限](../Examples/FlatFiberTensor.lean) | [解説](FLAT_FIBER_TENSOR.ja.md) |
| (197), (219), (220) | [章末問題 III.2 と Riemann–Roch](../Examples/CurveRiemannRoch.lean) | [解説](CURVE_RIEMANN_ROCH.ja.md) |

## コンパクト複素多様体上の Serre 双対

[III.2.121（本文 p.473）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=491) の (i) では、コンパクト Hausdorff 複素多様体 $X$ 上の有限局所自由層 $E$ に対し、II.3.61 の層コホモロジーが全次数で有限次元かつ Hausdorff となります。多様体の次元も層の階数も成分ごとに異なって構いません。

(ii) では $X$ が純次元 $n$ で、$0 \le q \le n$ とします。$E$ の階数は引き続き成分ごとに変わって構いません。`Serre.duality` は $H^q(X,E)$ から $H^{n-q}(X,\Omega^n \otimes E^*)$ の強双対への連続複素線形同型です。階数ごとの開閉部分で閉形式の代表を積分し、その和で双対性を表します。Kähler 計量は仮定しません。

```lean
import ANNS.ChapterIII.CompactSerreDuality

open ANNS.ChapterIII.ComplexGeometry

#check Serre.lemma_2_121_i
#check Serre.duality
#check Serre.duality_class
#check Serre.representatives
```

[双対写像と積分表示の解説](COMPACT_SERRE_DUALITY.ja.md)に対応する[利用例](../Examples/CompactSerreDuality.lean)を確認するには、プロジェクト直下で次を実行します。

```sh
lake build ANNS.ChapterIII.CompactSerreDuality
lake env lean Examples/CompactSerreDuality.lean
```

## カレント、L² 評価とコホモロジー

| ANNS | 内容 | Lean の利用例 |
| --- | --- | --- |
| III.2.96–99 | 正則部分上の積分、Weil 因子のカレントと Lelong–Poincaré 公式 | [式 (172)](../Examples/RegularIntegration.lean) · [閉性](../Examples/RegularStokesTheorem.lean) · [因子](../Examples/RegularWeilCurrent.lean) · [公式](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70) |
| III.2.100–104 | 局所ポテンシャルによる引き戻し、Lelong 数と閉かつ半正の (1,1) カレントの分解 | [制限](../Examples/InducedRestriction.lean) · [引き戻し](../Examples/PullbackByPotentials.lean) · [Lelong 数](../Examples/LelongNumbers.lean) · [Siu 分解](../Examples/SiuPotentialComparison.lean) |
| III.2.105–113 | Bochner–Kodaira–Nakano 恒等式、∂̄ 方程式の L² 解と特異計量での評価 | [恒等式](../Examples/BochnerKodairaNakano.lean) · [完備 Kähler の場合](../Examples/CompleteKahlerL2.lean) · [評価 (187)](../Examples/SingularHormander.lean) |
| III.2.114–118 | 形式とカレントによる Dolbeault の細層分解、通常とコンパクト台付きの層コホモロジーとの比較、局所ポテンシャル | [局所完全性](../Examples/DolbeaultGrothendieck.lean) · [比較同型](../Examples/DolbeaultComparison.lean) · [ポテンシャル](../Examples/OneOnePotentials.lean) |
| III.2.119–121 | 小平消滅定理、コンパクト Hermite 多様体上の調和代表と Serre 双対 | [小平消滅](../Examples/Kodaira.lean) · [Hodge 理論](../Examples/DolbeaultHodge.lean) · [双対性](../Examples/CompactSerreDuality.lean) |
| III.2.123–126 | ユニタリ平坦構造、Kähler 恒等式、∂∂̄ 補題と標準 Hodge 分解 | [平坦束](../Examples/UnitaryFlatBundles.lean) · [恒等式](../Examples/UnitaryHodgeTheory.lean) · [∂∂̄ 補題](../Examples/CompactKahlerDoubleLemma.lean) · [分解](../Examples/FlatHodgeDecomposition.lean) |

[III.2.126](FLAT_HODGE_DECOMPOSITION.ja.md) では、純次元のコンパクト Kähler 多様体上でユニタリ平坦構造を固定すると、分解が Kähler 計量の選び方によらないことを示します。スカラー係数では奇数次 Betti 数の偶数性と、空でない場合に Kähler 類の最高次までのべきが消えないことも扱います。

<a id="integration-current"></a>

### 正則部分での積分とその応用

- **III.2.96**　純 n 次元複素多様体内の純 p 次元閉解析集合（0 ≤ p ≤ n）上で、[式 (172)](REGULAR_INTEGRATION.ja.md) は正則部分上の絶対収束する積分を与えます。特異点の近くで切断関数の微分による誤差を評価し、[閉性と一意性](REGULAR_STOKES_THEOREM.ja.md)まで証明します。
- **III.2.98・99**　[各 Weil 因子の積分カレント](REGULAR_WEIL_CURRENT.ja.md)を一意に構成し、因子群からの加法準同型を得ます。各連結成分で恒等的に零でない正則関数には [`theorem_2_99_direct`](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70) を適用して、零因子の積分カレントについて Lelong–Poincaré 公式 (173) を得ます。
- **III.2.103**　[`theorem_2_103_direct`](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) は閉半正値 (1,1) カレントに対して、[Lelong 数の上位集合の解析性](SIU_ANALYTICITY.ja.md)と Siu 分解の存在と一意性を任意の正の複素次元で与えます。[式 (175)](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L44) の級数は各試験形式で絶対収束します。
- **III.2.139**　[`lemma_2_139_direct`](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L54) は因子の積分カレントの類と因子束の実第一 Chern 類の像を同定します。[式 (195)](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L47) は局所枠で曲率と対数項を使って表したものです。
- **III.2.113**　滑らかな多重劣調和排出関数をもつ Kähler 多様体上で、曲率に連続な正の下限をもつ特異計量を扱います。[`estimate_187`](../Examples/MetricSmoothApproximation.lean) は入力の弱閉性と二つの可積分性の下で、正次数の弱解と式 (187) の評価を与えます。

**積分カレントの定義に関する変更**　`Integration.IsIntegral.formula` は解析集合、純次元、式 (172) の証明を含みます。このフィールドから従来の `Source` は取り出せません。正則部分での計算には `IsIntegral.toRegular`、逆の変換には `IsIntegral.of_regular` を使えます。[両述語の同値](../ANNS/ChapterIII/AnalyticIntegral.lean#L77)に特異点解消は不要です。滑らかな固有改変を別に与えれば `IsIntegral.eq_current` でその上での積分と比較できます。

## 多重調和関数と多重劣調和関数

[III.2.88](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=468) は複素空間上の上半連続関数（値 −∞ を許す）が多重劣調和であることと、すべての正則単位円板への引き戻しが劣調和であることの同値を述べています。[Fornæss–Narasimhan の円板判定](FORNAESS_NARASIMHAN.ja.md)は特異点をもつ場合や非被約の場合も追加仮定なしで使えます。

[コンパクト連結空間での定数性の例](../Examples/Potentials.lean)では、一般の複素空間に対する定理の引数 `fn` に `DiskExtension.singular_disk_input` を渡せます。直接 `DiskExtension.theorem_2_88` で多重劣調和性を得て、III.2.91 を適用することもできます。

```sh
lake build ANNS.ChapterIII.FornaessNarasimhan ANNS.ChapterIII.ComplexMaximumPrinciple
lake env lean Examples/FornaessNarasimhan.lean
lake env lean Examples/Potentials.lean
python3 scripts/lookup.py III.2.88 --lean --match DiskExtension.theorem_2_88
python3 scripts/lookup.py 'III.2.(169)' --lean --match formula_169
```

| ANNS | 内容 | 解説と利用例 |
| --- | --- | --- |
| III.2.73–74、式 (169) | 尖点 $y^2=x^3$ の3回の点ブローアップで例外係数 2、3、6 を計算します。イデアル $(x,y^2)$ の主化には2回、その根基には1回の点ブローアップを使います。 | [尖点](CUSP_BLOWUPS.ja.md) · [非被約な点](FAT_POINT_BLOWUPS.ja.md) |
| III.2.75–79、式 (170) | 多重調和関数を局所的に分解します。ℂ* では周期から大域表示の対数係数が一意に決まります。 | [局所表示](PLURIHARMONIC.ja.md) · [大域表示の障害](PLURIHARMONIC_OBSTRUCTION.ja.md) |
| III.2.80–84、式 (171) | アフィン円板による判定と、正の次元で局所可積分な実関数が一意な多重劣調和代表をもつためのカレントの半正値条件を扱います。 | [直線による判定](PLURISUBHARMONIC.ja.md) · [カレント](PLURISUBHARMONIC_CURRENTS.ja.md) |
| III.2.85–86 | 狭義多重劣調和性の摂動による判定と、局所一様上界のある族の上包絡の上半連続正則化を示します。 | [狭義多重劣調和性](STRICT_PLURISUBHARMONIC.ja.md) · [上包絡](UPPER_ENVELOPES.ja.md) |
| III.2.87–89 | 局所延長による定義の埋め込みからの独立性と、共通零点で −∞ を取る対数型の例を扱います。 | [複素空間](SPACE_POTENTIALS.ja.md) · [円板判定](FORNAESS_NARASIMHAN.ja.md) · [局所条件からの導出](DISK_CRITERION.ja.md) · [対数極](LOGARITHMIC_POLES.ja.md) |
| III.2.90–91 | 最大値原理と定数性 | [最大値原理](COMPLEX_MAXIMUM.ja.md) |
| III.2.93–95 | 多様体上で閉多重極集合を越えて多重劣調和関数を延長できる条件は局所上界の存在です。連結多様体では補集合も連結です。 | [多重極集合](PLURIPOLAR.ja.md) · [除去](PLURIPOLAR_REMOVAL.ja.md) |

尖点の[式 (169)](CHAPTER_III_SUPPLEMENT.md) は `III.2.(169)`、Grauert の[固有直像定理](../ANNS/ChapterIII/ProperDirectImage.lean)は `III.2.169` と入力すると区別できます。

## 因子と特異点解消

因子、引き戻し、特異点解消の[主な宣言の利用例](../Examples/DivisorResolution.lean)があります。二次錐の例だけなら次の最初の2行で確認できます。

```sh
lake build ANNS.ChapterIII.QuadraticCone
lake env lean Examples/QuadraticCone.lean
python3 scripts/lookup.py III.2.68 --lean --match index_two
python3 scripts/lookup.py 'III.2.(168)' --lean --match formula_168
```

| 項目 | 結果と適用範囲 | 利用例 |
| --- | --- | --- |
| III.2.65、式 (165) | 局所方程式の逆数を枠に取って可逆層と標準有理型切断を構成します。多様体上では直線束を復元し、零因子の重複度を確認します。 | [DivisorLines](../Examples/DivisorLines.lean) |
| III.2.66 | 射影直線の一点 `[0:1]` に対応する直線束は普遍直線束の双対です。 | [ProjectivePoint](../Examples/ProjectivePoint.lean) |
| III.2.67 | 非被約空間も含め、有理型関数の茎と全商環を同一視し、単元群の層の短完全列を得ます。 | [CartierExact](../Examples/CartierExact.lean) |
| III.2.68 | 二次錐 `xy = z²` の指定した素因子 `D` について `div(x) = 2D` です。頂点の近傍で `mD` が Cartier 因子から来るのは `m` が偶数のときに限り、その逆も成立します。 | [QuadraticCone](../Examples/QuadraticCone.lean) |
| III.2.69 | 射影結節三次曲線には正規交叉があります。大域的な既約成分が滑らかでないため、単純正規交叉にはなりません。 | [SimpleNormalCrossings](../Examples/SimpleNormalCrossings.lean)・[ProperModifications](../Examples/ProperModifications.lean) |
| III.2.70 | 局所方程式の分子と分母が引き戻しの前後で非零因子となる表示を各点で選べれば、Cartier 因子の引き戻しは一意に存在します。 | [DivisorPullback](../Examples/DivisorPullback.lean) |
| 式 (166)–(167) | 点のブローアップで例外因子の係数を局所方程式の位数から計算します。狭義変換と全変換を区別し、指定された因子群上で押し出しを扱います。 | [PointTransforms](../Examples/PointTransforms.lean)・[StrictTransforms](../Examples/StrictTransforms.lean) |

### 主化と解消の適用範囲

- **III.2.71**　[コンパクト集合の近傍での一般形](ASSUMPTIONS.ja.md#local-principalization)は、滑らかな閉中心に沿う有限列を構成します。台がコンパクトなら `Marked.compact_support` によって多様体全体で主化できます。[滑らかな曲線](../Examples/CurvePrincipalization.lean)では恒等写像で足ります。
- **曲面上の主化**　[`surface_2_71`](../ANNS/ChapterIII/SurfaceLogResolution.lean#L38) では、コンパクト集合 K と I の台の交わりで周囲の次元が 2 なら、K の近傍で点ブローアップの有限列から対数解消を構成します。例外集合を含む単純正規交叉性と、式 (168) の有効 Cartier 因子の一意性まで得られます。[`surface_168`](../ANNS/ChapterIII/SurfaceSequenceNear.lean#L68) では次元の条件を非単項点に絞り、拡大イデアルを与える因子を構成します。
- **普遍ブローアップ**　[`existence`](../ANNS/ChapterIII/BlowupGluingExistence.lean#L31) は被約複素空間上で、局所有限生成イデアルが稠密な開集合上で単位イデアルなら、そのブローアップを固有改変として構成します。[用例](../Examples/UniversalBlowup.lean)には特異集合内で指定した滑らかな中心に沿う一段もあります。一般の特異点解消には、さらに中心の選択と局所有限性が必要です。
- **滑らかな中心**　多様体上で滑らかな閉中心が稠密な補集合をもつとき、ブローアップの全空間は多様体で、中心の全逆像も滑らかです。[`smooth_2_71`](../ANNS/ChapterIII/CenterIdealResult.lean#L51) は上の I の台を S として、K ∩ S の各点で S が滑らかで、ある重複度 m が [`RegularCenter.Test`](SMOOTH_CENTER_GEOMETRY.ja.md) を満たす場合を扱います。周囲の次元に制限を課さず、K の近傍で一段で主化し、式 (168) の一意な有効 Cartier 因子と単純正規交差性を得ます。K のコンパクト性は不要です。[根基イデアルの用例](../Examples/SmoothCenterGeometry.lean)もあります。
- **単項式の主化**　複素多様体上の局所有限生成イデアル層 I と、有限個の標識をもつ単純正規交差の族 D を考えます。`Presented I D w` は、全点で同じ有限非空の非負整数の指数表 w を使い、各茎で I が D の各成分の消滅イデアルの冪の積で生成されるという条件です。`Presented.resolve` は空間全体で対数解消を構成します。[`monomial_2_71`](../ANNS/ChapterIII/MonomialPullResolution.lean#L87) は任意の集合 K の近傍で、式 (168) の有効 Cartier 因子の存在と一意性も与えます。コンパクト性も純次元性も不要です。`Presented.uniform` は、空の中心を許せば全ての開制限で段数をそろえられることを示します。[仮定の詳細](MONOMIAL_PRINCIPALIZATION.ja.md)と[用例](../Examples/MonomialPrincipalization.lean)を参照してください。`import ANNS.ChapterIII.MonomialPullResolution` で `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.monomial_2_71` を利用できます。
- **指定集合上の単項式表示**　[`chart_2_71`](../ANNS/ChapterIII/MonomialSystemLocal.lean#L86) では、集合 K を含む一つの開座標近傍と、共通の空でない座標単項式の族を選びます。K の各点でその族が局所有限生成イデアルの茎を生成すれば、ある開近傍で対数解消と式 (168) が得られます。単項式は無限個でも構いません。[用例](../Examples/MonomialSeparation.lean)を参照してください。
- **III.2.72**　[任意のコンパクト集合を含む開近傍での構成](COMPACT_PART_RESOLUTION.ja.md)と、[両立する局所解消の貼り合わせ](LOCAL_RESOLUTION_SNC.ja.md)が得られます。[一般の被約複素空間の解消](RESOLUTION.ja.md)は大域的な順序を定めて両立する制限を構成します。
- **被約曲線の解消**　[`normalization_tower`](../ANNS/ChapterIII/CurveTowerResolution.lean#L48) は局所次元 1 以下の被約複素空間で、固定した正規化写像を点ブローアップの局所有限な塔に分解します。正則部分上の同型、特異集合の全逆像の単純正規交叉性も含みます。特異点が無限個でも相対コンパクトな開集合上で非自明な段は有限です。特異集合がコンパクトなら全体で有限列を取れます。
- **正規交差空間**　[上の結果](PARALLEL_RESOLUTION.ja.md)では各点の近傍ごとに周囲の多様体を選べます。枝の大域的な標識は不要です。次元・枝数の上界を仮定しない場合は、次元ごとに開かつ閉な部分に分け、各部分上で得た[有限列](LOCAL_BRANCH_RESOLUTION.ja.md)を全体の局所有限な列にまとめます。

[補足表](CHAPTER_III_SUPPLEMENT.md)で `III.2.(164)` から `III.2.(168)` は順に勾配不等式、局所枠、例外因子の重複度、押し出し、解消後のイデアルの式です。括弧のない `III.2.164` から `III.2.168` は順に消滅イデアル、岡–Cartan の定理、切断空間の位相、岡の第三連接定理、尖点の正規化を扱います。この5項目もすべて番号で検索できます。

## 複素空間、因子と連接層

[定理 III.2.163 岡の第二連接定理](../ANNS/ChapterIII/ComplexSecondCoherence.lean)を使うには、プロジェクトのルートで次を実行します。この例では零点定理、被約化、局所分枝と次元も扱います。

```sh
lake exe cache get
lake build ANNS.ChapterIII.LocalGeometry
lake env lean Examples/LocalGeometry.lean
```

別の項目を試すには、2か所の `LocalGeometry` を表の「利用例」欄の名前に置き換えます。番号のリンク先で仮定を確認できます。

| 対応と仮定 | 内容 | 利用例 |
| --- | --- | --- |
| [III.2.27–32](COMPLEX_SPACES.ja.md) | 解析的部分集合、閉部分空間と二重点 | [ComplexSpaces](../Examples/ComplexSpaces.lean) |
| [III.2.33–36](HOLOMORPHIC_MAPS.ja.md) | 正則写像の局所持ち上げと構造層の連接性 | [HolomorphicMaps](../Examples/HolomorphicMaps.lean) |
| [III.2.37–41、163–164](LOCAL_GEOMETRY.ja.md) | 零点定理、被約化、局所分枝と岡の第二連接定理 | [LocalGeometry](../Examples/LocalGeometry.lean) |
| [III.2.42–43](FINITE_PROJECTIONS.ja.md) | 有限分岐被覆と局所パラメータ表示 | [FiniteProjections](../Examples/FiniteProjections.lean) |
| [III.2.44–46、48](GLOBAL_GEOMETRY.ja.md) | 正則部分、大域既約成分と局所次元の上半連続性 | [GlobalGeometry](../Examples/GlobalGeometry.lean) |
| [III.2.47、49–51](CURVES_CODIMENSION.ja.md) | 節点三次曲線、次元の異なる成分と余次元 | [CurvesAndCodimension](../Examples/CurvesAndCodimension.lean) |
| [III.2.52–54、169](SINGULAR_FINITE.ja.md) | 特異点集合、有限写像と Grauert の固有直像定理 | [SingularAndFinite](../Examples/SingularAndFinite.lean) |
| [III.2.55–57](REAL_ANALYTIC_TOOLS.ja.md) | 解析集合に適合する三角形分割の構成と、主化を使わない勾配不等式 | [三角形分割](../Examples/RealAnalyticTools.lean) · [勾配](../Examples/GradientWithoutResolution.lean) |
| [III.2.58](BUNDLES_ON_SPACES.ja.md) | 被約複素空間の正則ベクトル束と局所自由層 | [BundlesOnSpaces](../Examples/BundlesOnSpaces.lean) |
| [III.2.59–60](DIVISORS_EQUATIONS.ja.md) | Weil 因子と超曲面の局所方程式 | [DivisorsAndEquations](../Examples/DivisorsAndEquations.lean) |
| [III.2.61–62](ORDERS_OF_VANISHING.ja.md) | 点と超曲面に沿う消滅次数 | [OrdersOfVanishing](../Examples/OrdersOfVanishing.lean) |
| [III.2.63](WEIGHTED_INTEGRABILITY.ja.md) | 対数型の重みに関する局所二乗可積分性 | [WeightedIntegrability](../Examples/WeightedIntegrability.lean) |
| [III.2.64、67](PRINCIPAL_DIVISORS.ja.md) | 有理型関数、主因子と Cartier 因子 | [PrincipalDivisors](../Examples/PrincipalDivisors.lean) |
| [III.2.64](PLANE_DIVISORS.ja.md) | 平面上の単項式とカスプの主因子 | [PlaneDivisors](../Examples/PlaneDivisors.lean) |

### ANNS の定義で岡と Grauert の定理を使う

- [III.2.163](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=525) は、非被約空間を含む複素空間上で、解析的部分集合の全消滅イデアル層の連接性を与えます。`common_generators` では一つの近傍と有限個の切断を選び、その近傍内の全点で茎を生成できます。III.2.164 では、閉部分空間のイデアルを短完全列で周囲のイデアルと比較します。
- [III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean) は II.3.99 の直像関手を使います。固有正則写像と連接層が与えられると、`theorem_2_169` は次数零を含む全次数の高次直像の連接性を与えます。通常の直像には `coherent_direct` を使います。始域と終域は非被約でも構いません。III.2.54 は次数零の場合を使い、有限写像のもとで局所次元を比較します。
- どちらも [III.2.29 の複素空間](COMPLEX_SPACES.ja.md)を用い、Hausdorff 性と第二可算性を仮定します。局所方程式を用いて第二可算性を外した Grauert の定理は [Oka の案内](OKA.ja.md)にあります。

### Cartan の定理 A・B と有限性

- [III.2.157・165](../Examples/OkaCartanSpaces.lean) では正則凸性と点の分離を使い、被約化に対する Oka の Stein 条件と比較します。[強1完備性との同値](../Examples/SteinVanishing.lean)も示します。非被約の場合も含めて Stein 空間の元の構造層上の連接加群について、大域切断が各茎を生成し、正次数のコホモロジーは消滅します。与えたコンパクト集合の近傍で共通の有限個の生成切断を選べます。
- [III.2.162](../Examples/OkaCartanDomains.lean) は §2.10 の正則凸包条件を使います。[Levi 問題の用例](../Examples/LeviEquivalences.lean)から、正則領域、多重劣調和排尽関数の存在や C² 境界の Levi 条件を出発点にできます。
- [III.2.174](../Examples/CartanSerreFiniteness.lean) は非被約を含むコンパクト複素空間上で、連接層のコホモロジーが全次数で有限次元かつ Hausdorff になることを示します。[Lelong 数の式](../Examples/LelongNumbers.lean)を探すときは `scripts/lookup.py` に `III.2.(174)` と括弧を付けて指定します。

### 利用時に確かめる仮定

- [III.2.55–56](ASSUMPTIONS.ja.md#real-analytic-triangulation) は周囲が純次元複素多様体の場合に `theorem_2_55_global`、`analytic_pair_global`、`compact_homology_global` が使えます。従来の `theorem_2_55`、`analytic_pair`、`compact_homology` の第1引数には `real_triangulation` を渡してください。[ホモロジーの結論](#triangulations)は任意の複素空間を周囲とする場合にも使えます。
- [III.2.57 と式 (164)](GRADIENT_WITHOUT_RESOLUTION.ja.md) は、臨界点も含めて解析曲線を使って勾配不等式を証明します。[主化を使う別証明](GRADIENT_RESOLUTION.ja.md)では [Lean の用例](../Examples/LocalHypersurfaces.lean)のとおり、`GradientBridge.principal_resolution Marked.principalization_input n` で任意次元の `PrincipalResolution n` を得られます。
- [III.2.67](PRINCIPAL_DIVISORS.ja.md) の Cartier 因子と Weil 因子の群同型は**複素多様体上**で示しています。局所分数の構成は特異空間や非被約空間でも使えます。

## §2.1–2.3　複素多様体、正則ベクトル束と Chern 曲率

たとえば III.2.22 で曲率と第一 Chern 類の関係を調べるには、プロジェクトのルートで次を実行します。

```sh
lake exe cache get
lake build ANNS.ChapterIII.ChernComparison
lake env lean Examples/ChernComparison.lean
```

別の項目を試すには、2か所の `ChernComparison` を表の「利用例」欄の名前に置き換えます。番号のリンク先に仮定や使い方をまとめました。

| 対応と仮定 | 内容 | 利用例 |
| --- | --- | --- |
| [III.2.1–5](COMPLEX_MANIFOLDS.ja.md) | アトラス、局所環付き空間と構造層の連接性 | [ComplexManifolds](../Examples/ComplexManifolds.lean) |
| [III.2.6](HERMITIAN_MANIFOLDS.ja.md) | Hermite 計量、基本形式と正規座標 | [HermitianManifolds](../Examples/HermitianManifolds.lean) |
| [III.2.7–8](SUBMANIFOLDS.ja.md) | 部分多様体の消滅イデアルと構造層 | [Submanifolds](../Examples/Submanifolds.lean) |
| [III.2.9–10](IMMERSIONS.ja.md) | 正則はめ込み、固有埋め込みと Levi 葉 | [Immersions](../Examples/Immersions.lean) |
| [III.2.11–12](HOLOMORPHIC_BUNDLES.ja.md) | 正則ベクトル束と局所自由層の対応 | [HolomorphicBundles](../Examples/HolomorphicBundles.lean) |
| [III.2.13–14、16](BUNDLE_MORPHISMS.ja.md) | 階数の跳びと層の核・像・余核 | [BundleMorphisms](../Examples/BundleMorphisms.lean) |
| [III.2.14–15](BUNDLE_OPERATIONS.ja.md) | 束の演算、Picard 群と原点のブローアップ | [BundleOperations](../Examples/BundleOperations.lean) |
| [III.2.15](POINT_BLOWUPS.ja.md) | 一般の複素多様体の一点ブローアップ | [PointBlowups](../Examples/PointBlowups.lean) |
| [III.2.17](VALUED_FORMS.ja.md) | 束値形式の Dolbeault 作用素 | [ValuedForms](../Examples/ValuedForms.lean) |
| [III.2.18](SHEAF_NOTATION.ja.md) | 点の極大イデアル、捻りとカレント | [SheafNotation](../Examples/SheafNotation.lean) |
| [III.2.19](BUNDLE_CONNECTIONS.ja.md) | 切断上の接続から束値形式への延長 | [BundleConnections](../Examples/BundleConnections.lean) |
| [III.2.20](CHERN_CONNECTIONS.ja.md) | Chern 接続の存在と一意性 | [ChernConnections](../Examples/ChernConnections.lean) |
| [III.2.21](LINE_CURVATURE.ja.md) | 局所重みと曲率類の計量独立性 | [LineCurvatureForms](../Examples/LineCurvatureForms.lean) |
| [III.2.22](CHERN_COMPARISON.ja.md) | 第一 Chern 類と実 de Rham コホモロジー | [ChernComparison](../Examples/ChernComparison.lean) |
| [III.2.23–24](SURFACE_METRICS.ja.md) | 射影直線・複素平面・単位円板の接束計量 | [SurfaceMetrics](../Examples/SurfaceMetrics.lean) |
| [III.2.25–26](PROJECTIVE_DEGREES.ja.md) | 整数次数と Fubini–Study 計量 | [ProjectiveDegrees](../Examples/ProjectiveDegrees.lean) |

III.2.12 では正則切断の層をとる操作が、同じ階数の正則ベクトル束と局所自由層の同型類の間に全単射を与えます。III.2.13 の複素直線上で座標関数を掛ける例では、原点でファイバー上の写像は零写像になる一方、層の射の核は零層です。

III.2.22 は、Hausdorff かつパラコンパクトな複素多様体上の正則直線束について、II.3.86 の第一 Chern 類を実係数に移したものと $(i/2\pi)\Theta_h$ の類を比較します。III.2.25 では、射影直線上で曲率の積分と遷移関数の巻き数から同じ整数次数が得られます。III.2.26 の商計量の曲率を付録の式 (395) から探すには、次の3行目を使います。

```sh
python3 scripts/lookup.py III.2.22 --lean --match proposition_2_22
python3 scripts/lookup.py III.2.25 --lean --match degree_tangent
python3 scripts/lookup.py 'III.2.(395)' --lean --match formula_395
```

## §1　複素 Euclid 空間の領域上の複素解析

| 内容 | 対応と仮定 | Lean での利用例 |
| --- | --- | --- |
| 双次数、正値性、正規座標と体積 | [III.1.1–10、25](POSITIVE_FORMS.ja.md) | [PositiveForms](../Examples/PositiveForms.lean) |
| 正カレントと測度、p = 1 と p = n | [III.1.5–6](ENDPOINT_CURRENTS.ja.md) | [EndpointCurrents](../Examples/EndpointCurrents.lean) |
| 複素 Hessian、定義関数と Levi 形式 | [III.1.11–17](LEVI_FORMS.ja.md) | [LeviForms](../Examples/LeviForms.lean) |
| Hartogs の定理、弱解と級数表示 | [III.1.18–23](HARTOGS.ja.md) | [SeparateAnalyticity](../Examples/SeparateAnalyticity.lean) |
| Cauchy 評価、Montel の定理、局所流と逆写像 | [式 (120)–(124) と本文](SEVERAL_VARIABLES.ja.md) | [SeveralVariables](../Examples/SeveralVariables.lean) |
| 引き戻しと座標不変性 | [式 (125)–(128)](COORDINATE_INVARIANCE.ja.md) | [CoordinateInvariance](../Examples/CoordinateInvariance.lean) |
| 球面上のノルム、完備化、固定領域での評価 | [III.1.24、27、28 と式 (113)–(119)](SELECTED_VARIABLES.ja.md) | [SelectedVariables](../Examples/SelectedVariables.lean) |
| Weierstrass の除法・準備定理、Noether 性、一意分解性 | [III.1.26、28–34 と局所代数](LOCAL_ALGEBRA.ja.md) | [LocalAlgebra](../Examples/LocalAlgebra.lean) |
| 関係層、近傍上の共通生成元、岡の第一連接定理 | [III.1.35–41 と Oka の定義の比較](COHERENCE.ja.md) | [FirstCoherence](../Examples/FirstCoherence.lean) |
| 消滅イデアル、行列の核、多項式関係、強 Noether 性 | [III.1.38–45 の証明の依存関係](../Verification/CoherentSheavesAudit.lean) | [CoherentSheaves](../Examples/CoherentSheaves.lean) |

初回はプロジェクトのルートで `lake exe cache get` を実行します。必要な結果だけ試す場合は、次の表から一組を選べます。

| 対象 | 部分ビルド | 利用例の検査 |
| --- | --- | --- |
| III.1.1–10, 25 | `lake build ANNS.ChapterIII.PositiveForms` | `lake env lean Examples/PositiveForms.lean` |
| III.1.5–6 | `lake build ANNS.ChapterIII.EndpointCurrents` | `lake env lean Examples/EndpointCurrents.lean` |
| III.1.11–17 | `lake build ANNS.ChapterIII.LeviForms` | `lake env lean Examples/LeviForms.lean` |
| III.1.18–23 | `lake build ANNS.ChapterIII.SeparateAnalyticity` | `lake env lean Examples/SeparateAnalyticity.lean` |
| (120)–(124) | `lake build ANNS.ChapterIII.SeveralVariables` | `lake env lean Examples/SeveralVariables.lean` |
| (125)–(128) | `lake build ANNS.ChapterIII.CoordinateInvariance` | `lake env lean Examples/CoordinateInvariance.lean` |
| III.1.41 | `lake build ANNS.ChapterIII.OkaFirst` | `lake env lean Examples/FirstCoherence.lean` |
| III.1.28–34 | `lake build ANNS.ChapterIII.LocalAlgebra` | `lake env lean Examples/LocalAlgebra.lean` |
| III.1.24, 27 | `lake build ANNS.ChapterIII.SelectedVariables` | `lake env lean Examples/SelectedVariables.lean` |

## 同じ番号に複数の結果がある場合

III.1.18 では、局所二乗可積分な弱解から得られる正則代表元と、連続性を仮定して元の関数自身の正則性を示す場合を区別します。III.1.19 の一意性は開集合の各点での一致です。[III.1.41 への応用](../ANNS/ChapterIII/HartogsRelations.lean)もあります。

```sh
python3 scripts/lookup.py III.1.18 --lean --limit 2
python3 scripts/lookup.py III.1.19 --lean --match weak_iff_analytic_representative
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 1
python3 scripts/lookup.py III.1.P365 --lean --match compactAlgebra_complete
```

たとえば III.1.28 では、正則関数の芽に対する除法と、固定した円柱上での商のノルム評価を別々に取り出せます。後者では除数を正規化し、摂動の大きさに条件を置きます。次のコマンドはそれぞれの `import` と `#check` を出力します。

```sh
python3 scripts/lookup.py III.1.28 --lean --match theorem_1_28
python3 scripts/lookup.py III.1.28 --lean --match division_on_cylinder
```

除法定理、準備定理、正則関数の芽の環に関する III.1.33 は同じモジュールから確認できます。

```lean
import ANNS.ChapterIII.LocalAlgebra

#check ANNS.ChapterIII.Weierstrass.theorem_1_28
#check ANNS.ChapterIII.Weierstrass.theorem_1_29
#check ANNS.ChapterIII.theorem_1_33
```

III.1.18–19 の仮定と結論を比較するには、次の宣言を参照してください。最後の宣言は III.1.20 と III.1.22 に共通です。

```lean
import ANNS.ChapterIII.HartogsWeak

#check ANNS.ChapterIII.theorem_1_18
#check ANNS.ChapterIII.remark_1_19
#check ANNS.ChapterIII.theorem_1_18_continuous
#check ANNS.ChapterIII.Hartogs.Separate.analytic
```

## 岡の定理を利用する箇所

[定義 III.1.36](../ANNS/ChapterIII/CoherentDefinition.lean) では、近傍内のすべての茎を同じ有限組で生成する条件を、有限型と有限自由層からの射の核を使った条件と比較します。[定理 III.1.41](../ANNS/ChapterIII/OkaFirst.lean) はこの同値を介して [Oka の定理](../Oka/FirstCoherence.lean) を適用します。[依存関係の検査](../Verification/FirstCoherenceAudit.lean)では、同値の証明に岡の定理が入らず、III.1.41 の証明には実際に使われることを確認します。III.1.37 は式 (135) と茎での生成など数学的内容を対象にしています。

[III.1.44](../ANNS/ChapterIII/StrongNoetherian.lean) は Oka の有向族に対する停留定理を適用します。コンパクト集合全体に対して、共通の近傍と添字が得られます。III.1.45 では、大域切断の族から、各相対コンパクトな開集合で十分な有限部分族を選べます。

## 収録したソース

[Oka 0.1135.0](OKA.ja.md) は独立した名前空間で収録しています。[第III章の出典記録](CHAPTER_III_SOURCES.json)で import とハッシュを確認できます。III.2.8 の消滅イデアルの計算には、[座標部分空間](../Oka/CoordinateKernel.lean)と[局所的な一次結合](../Oka/NullDivision.lean)に関する補題を使います。[Oka との接続](OKA_CONNECTIONS.ja.md)、[上田理論の出典](UEDA_SOURCES.md)、[第三者の成果の出典](THIRD_PARTY_NOTICES.md)、[検証記録](VERIFICATION.md)も参照してください。
