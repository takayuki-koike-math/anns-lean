# III.2.72　局所有限な非特異化と自然数順の解消塔の差

[III.2.72 の適用範囲](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.LocalResolutionDifference
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
#check strict_difference
#check locally_finite_not_tower
#check surface_smoothing
#check Split.tower_iff
#check tower_iff_compact_components
#check Smoothing.noncompact_component
```

ANNS v1.2 p.442 の注意 III.2.72 で、局所有限性と段の順序は別の条件です。[自然数順の大域的な解消塔への反例](NATURAL_TOWER_COUNTEREXAMPLE.ja.md) と **同一の被約曲面** について次の二点を合わせて証明します。

* 非特異空間からの一つの固有改変があり、正則部分上で同型です。この射は相対コンパクトな各開部分の上で滑らかな中心のブローアップの有限列に分解できます。
* 非特異空間からこの曲面へのどの射にも、同じ局所有限性を持つ自然数順の解消塔は存在しません。有限列の不存在には `no_finite` を使えます。

[定理](../ANNS/ChapterIII/LocalBlowDifference.lean) は新しい仮定を必要としません。[解消の構成](../ANNS/ChapterIII/LocalBlowSurface.lean) には整関数 φ と φ(0) ≠ 0 で十分です。y ≠ 0 の特異点では二重正規交差を座標で確認し、y = 0 の特異点は集積点のない例外集合にまとめます。高い位数の零点は自然数順の塔の不存在に用います。一般の被約複素空間での存在はこの例からは従いません。

同じ例で、二つの塔を合成すれば非特異化を得られます。また W を特異集合とし各成分がコンパクトなら、自然数順の塔そのものを構成できます。[連結成分と複数の塔](LOCAL_RESOLUTION_SERIES.ja.md) を参照してください。

## 一致する条件

[指定した固有改変の比較](../ANNS/ChapterIII/LocalBlowTowerSplit.lean) では、集合 W の外で同型であることなどを含む `Over π W` と、W の各連結成分のコンパクト性を仮定します。この場合、同じ π について、相対コンパクトな開集合上での有限分解 `OnOpens` と自然数順の `Tower` の存在が同値です。反例の特異集合は連結で非コンパクトです。

[利用例](../Examples/LocalResolutionDifference.lean) と [依存検査](../Verification/LocalResolutionDifferenceAudit.lean) を収録。
