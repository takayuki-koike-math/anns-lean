# Oka 0.1135.0 · Selected results / 主な結果

[Setup](OKA.md) · [導入方法](OKA.ja.md) · [Examples / 利用例](../Examples/OkaHyper.lean) · [Source hashes / ソースのハッシュ](OKA_SOURCES.json)

These 23 results are indexed separately from the numbered ANNS entries. Five new entries cover complexes and hypercohomology.

講義ノートの番号別索引と分けて23件を収録しています。新しい5件では複体と超コホモロジーを扱います。

## Hypercohomology and base change / 超コホモロジーと底変換

The first result requires coherent cohomology sheaves. The next four use complexes with coherent terms. The finite disc test concerns specialization on the pulled-back families. It makes no assertion about specialization on the original base.

最初の結果ではコホモロジー層の連接性を、次の4件では複体の各項の連接性を仮定します。有限個の円板で判定するのは、円板に引き戻した族の特殊化です。元の底上の特殊化は結論に含みません。

| Import and declaration / モジュールと宣言 | Scope | 仮定と結論 |
| --- | --- | --- |
| [`Oka.HyperGrauert`](../Oka/HyperGrauert.lean#L55)<br>`Ringed.IsComplexSpace.hyper_grauert` | Let f be a proper holomorphic map of complex spaces with Hausdorff source. For a bounded-below derived object K with coherent cohomology sheaves, every cohomology sheaf of the derived direct image of K is coherent. | 始域が Hausdorff な複素空間の間の固有正則写像 f を考えます。下に有界な導来圏の対象 K の各コホモロジー層が連接なら、K の導来順像のコホモロジー層は全次数で連接です。 |
| [`Oka.HyperFlatBaseChange`](../Oka/HyperFlatBaseChange.lean#L35)<br>`AnalyticSpace.Cohomology.flat_hyperChange` | Let K be a bounded-below complex of coherent sheaves and f proper on the support of each term. For a Cartesian square with a flat base change map, the hypercohomology comparison is an isomorphism in every degree. No upper bound on K is required. | 連接層の下に有界な複体 K の各項の台上で f が固有とします。平坦な底変換によるファイバー積の図式では、超コホモロジーの比較射は全次数で同型です。複体の上側の有界性は仮定しません。 |
| [`Oka.HyperSemicontinuity`](../Oka/HyperSemicontinuity.lean#L67)<br>`AnalyticSpace.Cohomology.fibre_jump` | Assume each term of a bounded-below complex is coherent and flat over the base, and f is proper on each support. For any degree n and threshold r, the points where the fibre hypercohomology in degree n has dimension at least r form an analytic subset, even on a nonreduced base. | 下に有界な複体の各項が連接で底上平坦であり、各項の台上で f が固有とします。任意の次数 n と非負整数 r について、ファイバーの n 次超コホモロジーの次元が r 以上の点全体は、底が非被約でも解析的部分集合です。 |
| [`Oka.HyperDiscSample`](../Oka/HyperDiscSample.lean#L71)<br>`AnalyticSpace.Cohomology.finite_disc_test` | Assume a bounded-below complex has coherent terms, f is proper on each support, and their images are locally finite. Assume termwise flatness along the fibre over y. In any neighbourhood of y one finite family of discs centred at y suffices, in every degree, to test whether specialization after pullback is an isomorphism on every such disc. | 下に有界な複体の各項が連接で、各項の台上で f が固有、台の像の族が局所有限とします。y 上のファイバーに沿って各項が平坦なら、y を中心とするすべての正則円板に引き戻した後の特殊化の同型性を、y の任意の近傍内に選んだ全次数共通の有限個の円板で判定できます。 |
| [`Oka.HyperArrowOpen`](../Oka/HyperArrowOpen.lean#L58)<br>`AnalyticSpace.Cohomology.derived_failure` | Consider a map between bounded-below complexes with coherent terms flat over the base. For both complexes assume properness on each support and local finiteness of the family of their images. The points where the induced map on fibre hypercohomology fails to be an isomorphism in at least one degree form an analytic subset. | 下に有界な二つの複体の間の射を考えます。両複体の各項が連接で底上平坦であり、各項の台上で f が固有、台の像の族が局所有限とします。ファイバーの超コホモロジーに誘導される射が、ある次数で同型にならない点全体は解析的部分集合です。 |

## Generic base change and stratification / 稠密開集合上の底変換と層別化

The first five entries use [complex analytic spaces](../Oka/AnalyticSpace.lean). In the first row, the comparison starts with the original family. In the next two, first pull the family back to a stratum and then compare under further base change.

最初の5件では[複素解析空間](../Oka/AnalyticSpace.lean)を使います。1行目では元の族の高次順像を比較します。2・3行目では各層片に引き戻した族を出発点として、そこからの底変換を扱います。

| Import and declaration / モジュールと宣言 | Scope | 仮定と結論 |
| --- | --- | --- |
| [`Oka.GenericCohomologyTheorem`](../Oka/GenericCohomologyTheorem.lean#L47)<br>`Cohomology.Generic.generic` | Let f be proper on the support of a coherent sheaf M and let the base be reduced. There is an analytic subset E with dense complement U. Over U, M is flat over the base and all higher direct images are locally free. Every analytic base change into this open set gives isomorphisms in all degrees. | 底が被約で、連接層 M の台上で f が固有とします。ある解析的部分集合を除いた稠密開集合上で、M は底上平坦となり、各高次順像は局所自由です。この開集合への任意の解析的底変換で全次数の比較射が同型になります。 |
| [`Oka.GenericCohomologyPieces`](../Oka/GenericCohomologyPieces.lean#L36)<br>`Cohomology.Generic.strata` | Let f be proper on the support of a coherent sheaf M. The base may be nonreduced. It admits a stratification by connected smooth pieces satisfying the frontier condition. On each piece the fibre cohomology dimensions are constant and the pulled-back family satisfies OnBase. | 連接層 M の台上で f が固有とします。底は非被約でもよく、境界条件を満たす連結な正則層片に分割できます。各層片上でファイバーのコホモロジー次元は各次数で一定になり、引き戻した族は OnBase を満たします。 |
| [`Oka.GenericCohomologyLayers`](../Oka/GenericCohomologyLayers.lean#L34)<br>`Cohomology.Generic.on_base` | Assume M is coherent, f is proper on its support and the pullback along i satisfies OnBase at every point. The pulled-back coefficient sheaf is flat over the new base. Its higher direct images are locally free and commute with all further analytic base changes. The initial comparison along i need not be an isomorphism. | 連接層 M の台上で f が固有であり、i による引き戻しが各点で OnBase を満たすとします。引き戻した係数層は新しい底上で平坦となり、その高次順像は局所自由で、任意のさらなる解析的底変換と可換です。最初の i に沿う比較射の同型性は結論に含みません。 |
| [`Oka.RelativeFlatnessTheorem`](../Oka/RelativeFlatnessTheorem.lean#L33)<br>`RelativeFlatness.analytic` | For any holomorphic map f from X to Y and coherent sheaf M on X, the points where the stalk of M fails to be flat over the local ring at the image form an analytic subset of X. No properness is required. | 任意の正則写像 f と始域上の連接層 M に対し、M の茎が像の点の局所環上で平坦でない点全体は始域の解析的部分集合です。固有性は仮定しません。 |
| [`Oka.SmoothLocusSingular`](../Oka/SmoothLocusSingular.lean#L35)<br>`SmoothLocus.analytic` | For a complex analytic space X, the points at which the local ring is not regular form an analytic subset. X may be nonreduced and its irreducible components may have different dimensions. | 複素解析空間 X で局所環が正則でない点全体は解析的部分集合です。X は非被約でもよく、既約成分ごとに次元が異なる場合も含みます。 |

## Direct images and cohomology / 順像とコホモロジー

Let `M` be a coherent sheaf. The first two rows use the ringed space formulation. The remaining rows use the category of analytic spaces.

`M` は連接層とします。最初の2行では環付き空間による表示を、以降は解析空間の圏を使います。

| Import and declaration / モジュールと宣言 | Scope | 仮定と結論 |
| --- | --- | --- |
| [`Oka.RingedDimensionTheorem`](../Oka/RingedDimensionTheorem.lean#L36)<br>`grauert_dimension` | A proper holomorphic map with Hausdorff source gives coherent higher direct images, support inclusions and stalk dimension bounds in every degree. | 始域が Hausdorff な固有正則写像について、全高次順像の連接性、台の包含、茎の次元評価を得ます。 |
| [`Oka.RingedDimensionCartanSerre`](../Oka/RingedDimensionCartanSerre.lean#L44)<br>`cartan_serre_compact` | On a compact Hausdorff complex space, cohomology is finite dimensional with a common vanishing bound for all coherent sheaves. | コンパクト Hausdorff 複素空間上で、コホモロジーは有限次元となり、全連接層に共通の消滅上界があります。 |
| [`Oka.FibreDimensionJumpBound`](../Oka/FibreDimensionJumpBound.lean#L54)<br>`higher_bound` | If `f` is proper on the support of `M` and that support has dimension at most `n+q`, the support of the degree-`q` direct image has dimension at most `n`. | 台上で固有な写像について、`M` の台の次元が `n+q` 以下なら、第 `q` 次順像の台の次元は `n` 以下です。 |

## Top degree / 最高次数

Assume `f` is proper on the support of `M`. At each base point `y` in question, assume the intersection of the fibre with that support has dimension at most `q`. For base change, check this at every point in the image of the new base. The theorem does not extend this conclusion to all lower degrees.

`f` は `M` の台上で固有とします。対象となる各点 `y` で、ファイバーと台の交わりの次元が `q` 以下と仮定します。底変換では新しい底の像の全点で確認します。下の次数すべてについて同じ結論を与える定理ではありません。

```lean
import Oka.TopDegreeUniversal

#check Oka.Grauert.AnalyticSpace.TopDegree.base_change
```

| Import and declaration / モジュールと宣言 | Scope | 仮定と結論 |
| --- | --- | --- |
| [`Oka.TopDegreeUniversal`](../Oka/TopDegreeUniversal.lean#L23)<br>`base_change` | The canonical comparison map in degree `q` is an isomorphism. No flatness or reducedness is required. | 平坦性や被約性を仮定せず、第 `q` 次の標準底変換射が同型になります。 |
| [`Oka.TopDegreeThickQuotient`](../Oka/TopDegreeThickQuotient.lean#L34)<br>`jetEquiv` | The degree-`q` cohomology of the thickened fibre is the direct image stalk modulo the `(n+1)`st power of the maximal ideal at `y`. | 無限小ファイバー上の第 `q` 次コホモロジーを、同次数の順像の茎の極大イデアル `(n+1)` 乗による商と同一視します。 |
| [`Oka.TopDegreeThickInterpolation`](../Oka/TopDegreeThickInterpolation.lean#L69)<br>`thick_interpolate` | On a Stein base, global classes interpolate classes over a closed discrete set, with the order chosen separately at each point. | 底が Stein なら、閉離散集合の各点で厚さを指定し、各無限小ファイバー上の類を大域類で補間できます。 |
| [`Oka.TopDegreeThickLocal`](../Oka/TopDegreeThickLocal.lean#L27)<br>`thick_upper_at` | One neighbourhood of `y` bounds the degree-`q` cohomology dimensions by the values at `y` for all thicknesses simultaneously. | 一つの近傍で、すべての厚さについて第 `q` 次コホモロジーの次元を `y` での値以下に抑えます。 |

## Principal parts and Stein spaces / 主部と Stein 空間

These results have their own hypotheses. The preceding bound on fibre dimensions is unnecessary.

以下の結果には、前節のファイバー次元の上界は不要です。

| Import and declaration / モジュールと宣言 | Scope | 仮定と結論 |
| --- | --- | --- |
| [`Oka.PrincipalPartsChange`](../Oka/PrincipalPartsChange.lean#L19)<br>`changeIso` | Relative principal parts of a coherent sheaf commute with arbitrary analytic base change. Neither properness nor flatness is required. | 固有性や平坦性を仮定せず、連接層の相対主部は任意の解析的底変換と可換です。 |
| [`Oka.PrincipalPartsBoundedTest`](../Oka/PrincipalPartsBoundedTest.lean#L31)<br>`relative_profile` | The relative Hilbert–Samuel function of a coherent sheaf satisfies the `Profile` hypotheses used below. | 連接層の相対 Hilbert–Samuel 関数が次の2行の `Profile` の条件を満たします。 |
| [`Oka.PrincipalPartsUpper`](../Oka/PrincipalPartsUpper.lean#L44)<br>`Profile.upper` | Near any point, a single neighbourhood gives upper semicontinuity in every order at once. | 各点で全次数に共通の近傍を取って上半連続性を示します。 |
| [`Oka.PrincipalPartsComparison`](../Oka/PrincipalPartsComparison.lean#L35)<br>`Profile.determine` | On a neighbourhood of a compact set, equality of profiles can be tested through one finite order. | コンパクト集合のある近傍では、共通の有限次数までの値で数列の一致を判定できます。 |
| [`Oka.ForsterSupportDimension`](../Oka/ForsterSupportDimension.lean#L27)<br>`generators_on_support` | On a Stein space, if each stalk needs at most `n` generators and the support has dimension at most `d`, then `n+d` global sections suffice. | Stein 空間上で、各茎が `n` 個以下で生成され、台の次元が `d` 以下なら、`n+d` 本の大域切断で生成できます。 |
| [`Oka.SectionRingDimension`](../Oka/SectionRingDimension.lean#L56)<br>`bijective_dimension` | For a finite-dimensional Stein target, pullback gives a bijection between holomorphic maps and unital complex algebra maps on global functions in the opposite direction. | 有限次元の Stein 空間を終域とすると、正則写像は逆向きの大域正則関数環の単位的複素代数準同型と一対一に対応します。 |
