# III.2.72　自然数順で全体を解消する塔に対する障害の判定

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.NaturalTrialObstruction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
#check Contact.lift
#check Trial.lifts
#check Unbounded.no_tower
#check Unbounded.no_input
#check Sheets.singular_iff
#check Sheets.detects
#check Sheets.Arcs.both
```

ANNS v1.2 p.442 では、各相対コンパクト開集合の上で非自明な段が有限個となることを局所有限性と呼びます。ここではさらに全空間で各段が自然数で添字付けられる `Tower` を調べています。[特異集合がコンパクトな場合](SAMUEL_COMPACT_RESOLUTION.ja.md)の有限解消はこの条件を満たします。

[試験曲線を持ち上げる補題](../ANNS/ChapterIII/NaturalContactLift.lean)から、[有限列の最後で二枝にまたがる試験を得る補題](../ANNS/ChapterIII/NaturalTrial.lean)を示し、[障害判定](../ANNS/ChapterIII/NaturalObstruction.lean)に用います。`Unbounded R` と `Detects R K` が成立すると、R の解消はこの形の塔では実現できません。

[二枚のグラフの和](../ANNS/ChapterIII/NaturalSurface.lean)は z=0 と z=y²−xφ(x)² で与えます。特異集合の[固有パラメータ表示](../ANNS/ChapterIII/NaturalCurve.lean)、[検出集合](../ANNS/ChapterIII/NaturalScattered.lean)、[二枝の分離](../ANNS/ChapterIII/NaturalArcs.lean)を証明しています。この例の `Unbounded` は[反例の構成](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)で証明します。一般の局所有限な構成や固有改変の存在を否定する結論は含みません。

[利用例](../Examples/NaturalTrialObstruction.lean)と[依存検査](../Verification/NaturalTrialObstructionAudit.lean)。
