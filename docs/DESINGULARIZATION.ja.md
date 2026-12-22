# III.2.72　抽象的な被約複素空間の特異点解消

ANNS v1.2 p.442。[利用できる定理と旧版からの移行](RESOLUTION.ja.md) · [追加仮定](ASSUMPTIONS.ja.md#desingularization-tower)

被約複素空間で**特異集合の各連結成分がコンパクト**なら、[`IdentityGluing.Neighbourhoods.resolve_compact_components`](../Examples/LocalResolutionSeries.lean) により、自然数順の一つの塔から非特異空間を始域とする固有改変を構成できます。正則部分上では同型で、特異集合の全逆像は単純正規交差です。特異集合全体のコンパクト性も、次元や各成分での解消の長さの一様な上限も要りません。相対コンパクト開集合上での有限分解には `desingularize_compact_components` を使います。

一方、[旧入力への反例となった被約曲面](../Examples/LocalResolutionDifference.lean)では、特異集合は連結かつ非コンパクトです。`LocalBlowups.strict_difference` は、相対コンパクト開集合上で有限分解をもつ一つの固有改変によってこの曲面を非特異化します。[`two_not_one` と `essential_limit`](../Examples/LocalResolutionSeries.lean) により、二つの塔を合成すれば非特異化でき、自然数順の一つの塔では足りず、最初の塔の極限段階が必要と分かります。

[各連結成分と複数の塔](LOCAL_RESOLUTION_SERIES.ja.md) · [局所有限な非特異化と自然数順の塔の差](LOCAL_RESOLUTION_DIFFERENCE.ja.md)

```lean
import ANNS.ChapterIII.LocalResolutionSeries
import ANNS.ChapterIII.LocalResolutionDifference
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check IdentityGluing.Neighbourhoods.resolve_compact_components
#check LocalBlowups.strict_difference
#check LocalBlowups.essential_limit
#check LocalBlowups.two_not_one
```

[`Marked.CompactPart.finite_near`](../Examples/CompactPartResolution.lean) は、被約複素空間の任意のコンパクト集合を一つの開近傍に収め、その上で有限対数的解消を構成します。空間もその特異集合もコンパクトとは限りません。[局所有限分解](../Examples/LocalResolutionFactors.lean)では、**同じ固有改変**を固定し、各相対コンパクト開集合への制限の有限分解を考えます。

[`LocalBlowups.Compatible.log_singular`](../Examples/LocalResolutionSNC.lean) による貼り合わせには **有向な開被覆と、そこで両立する最終射** が必要です。各開集合での有限解消の存在だけでは両立性は得られません。一般にこれらのデータを構成する問題は未解決です。

**特異集合がコンパクトな被約複素空間では有限解消が得られます。** 空間全体は非コンパクトでも構いません。正則部分の上で同型になり、特異集合の逆像が単純正規交差となる解消を構成します。

```lean
import ANNS.ChapterIII.SamuelSaturateResolution
import ANNS.ChapterIII.NaturalCounterexample
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.Samuel.compact_singular_resolution
#check Marked.Samuel.compact_resolution
#check NaturalTower.Sheets.counterexample
#check NaturalTower.Sheets.not_desingularizationInput
```

[旧入力の反例](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)が否定するのは、任意の被約複素空間について全空間で一つの自然数列として並ぶ解消塔を要求する `DesingularizationInput` です。原文の局所有限な一般形は未解決です。[旧版の用例](../Examples/Desingularization.lean)のうち、この旧入力を仮定する含意は幾何的な解消の存在を与えません。

## 解消の存在を仮定せずに使える場合

```lean
import ANNS.ChapterIII.TowerLocallyHypersurface
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.hypersurface_near_2_72
#check IdentityGluing.Neighbourhoods.isolated_hypersurfaces
#check IdentityGluing.Neighbourhoods.locally_hypersurface_components
#check IdentityGluing.Neighbourhoods.mixed_components
#check IdentityGluing.Neighbourhoods.by_components
#check IdentityGluing.Neighbourhoods.connected_test
#check IdentityGluing.Neighbourhoods.compact_connected_test
```

- [`Marked.hypersurface_near_2_72`](../ANNS/ChapterIII/MarkedHypersurfaceDropResolution.lean) は、被約複素空間の特異集合 S がコンパクトで、S を含む一つの開近傍が複素多様体の超曲面として閉埋め込みできるときに、有限列で解消を与えます。
- [`isolated_hypersurfaces`](../ANNS/ChapterIII/TowerMixedResolution.lean) は S が離散で、各特異点の近傍がそれぞれ超曲面として表示できる場合を扱います。S のコンパクト性は不要です。
- [`locally_hypersurface_components`](../ANNS/ChapterIII/TowerLocallyHypersurface.lean) は、S の各連結成分がコンパクトで、`Marked.LocallyHypersurface R` が成り立つ場合です。各特異点の近傍と周囲の複素多様体は点ごとに選べ、S 全体がコンパクトでなくても構いません。
- [`mixed_components`](../ANNS/ChapterIII/TowerMixedComponents.lean) では S の各点 x で、局所次元が1以下、局所正規交差、または「S のうち x を含む連結成分がコンパクトで、かつ x の近くで超曲面表示をもつ」のいずれかを示します。点ごとに場合が異なってもよく、最初の2条件では成分のコンパクト性は要りません。従来の `mixed_2_72` の孤立超曲面特異点も含みます。

得られる固有改変は正則部分上で同型で、特異集合の被約逆像は単純正規交差です。各相対コンパクトな開集合の上では非自明な段は有限個です。

[`by_components`](../ANNS/ChapterIII/TowerComponentResolution.lean) は一般の被約複素空間での解消を、S の各連結成分全体のある開近傍での解消に帰着します。成分のコンパクト性や解消同士の整合性は不要ですが、各近傍での解消は必要です。

[`connected_test`](../ANNS/ChapterIII/TowerConnectedTest.lean) では、R の開部分空間のうち特異集合が空でなく連結なものについて解消を示せば十分です。S の各連結成分がコンパクトなら [`compact_connected_test`](../ANNS/ChapterIII/TowerOpenCoverTest.lean) により、さらに特異集合がコンパクトな場合に絞れます。[利用例](../Examples/LocalHypersurfaces.lean)には `connected_test` による帰着と III.2.71 を III.2.57 の別証明に渡す例があります。

## 個別の解消を用いる場合

[局所解消の大域化](LOCAL_RESOLUTION_DESCENT.ja.md) の `IdentityGluing.Neighbourhoods.isolated_germs` は特異集合が離散な場合に、それぞれの特異点の近傍で滑らかな空間に至る有限列を用います。局所次元が1以下の被約複素空間では、[正規化写像を点ブローアップの塔に分解する定理](CURVE_RESOLUTION_TOWER.ja.md) が無限個の特異点にも適用できます。

[主化](LOG_RESOLUTIONS.ja.md)や [有限段階からの解消の構成](STATIONARY.ja.md) は、それぞれの仮定を満たす対象に引き続き適用できます。旧入力を引数として受け取る21宣言の一覧と推奨宣言は[依存検査の解説](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)を参照してください。
