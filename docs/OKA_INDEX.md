# Oka 0.750.0 · Selected additions / 主な追加結果

[Setup](OKA.md) · [導入方法](OKA.ja.md) · [Source hashes](OKA_SOURCES.json)

Oka 0.750.0 adds 243 modules to the 3,228 in 0.640.0. The earlier module sources are unchanged. The links below point directly to the Lean declarations. These results are separate from the numbered ANNS index.

Oka 0.640.0 の 3,228 モジュールをそのまま保ち、243 モジュールを追加しました。リンク先は各宣言の定義行です。講義ノートの番号別索引とは別に収録しています。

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
