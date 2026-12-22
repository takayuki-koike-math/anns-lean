# III.2.72　枝数による正規交差の解消

ANNS v1.2 p.442。**各点で局所的に正規交差の表示を持つ被約複素空間** に対する結果です。複素多様体に閉埋め込みした像が、単純正規交差する有限個の超曲面の被約な和だとします。点ごとに異なる周囲の多様体と標識を選べます。枝が大域的な成分として分離していることは仮定しません。

```lean
import ANNS.ChapterIII.LocalBranchResolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
#check Depth.formula
#check LocalCrossing.nc_iff
#check LocalCrossing.bounded_2_72
#check LocalCrossing.dimension_2_72
#check LocalCrossing.remark_2_72
#check LocalCrossing.NC.connected
#check LocalCrossing.NC.near_compact
#check LocalCrossing.normal_2_72
#check LocalCrossing.normal_embedded
```

* [枝数](../ANNS/ChapterIII/DepthFormula.lean) は局所的な既約成分を数えます。各表示で点を通る枝の数と一致するため、枝数の最大層が大域的に定まります。[中心の選択](../ANNS/ChapterIII/LocalCrossingStage.lean) はこの滑らかな閉部分を用います。枝の番号を合わせる必要はありません。
* [解消](../ANNS/ChapterIII/LocalCrossingResolution.lean) は枝数の上限が n+1 なら高々 n 段です。特異集合がコンパクトなら、枝数の上界を構成し、滑らかな固有改変、正則部分上の同型、特異集合の全逆像の単純正規交差性を備えた有限列と定常な塔が得られます。旧来の [共通の表示](NEIGHBORHOOD_RESOLUTION.ja.md) で A 成分なら、上限は A−1 に改善されます。
* 次元の上限が d なら高々 d 段です。連結な場合と任意のコンパクト集合の近傍では、数値の上界を指定せず有限解消が得られます。[既存の正規交差の定義](../ANNS/ChapterIII/LocalCrossingHypersurface.lean) からも適用でき、周囲の多様体が d+1 次元以下なら被約な超曲面を高々 d 段で解消できます。

一般の被約複素空間と自然数順の塔については[旧入力への反例](RESOLUTION.ja.md)を参照してください。Oka 第258–261分冊の31本を採用しました。[利用例29件](../Examples/LocalBranchResolution.lean) と [公理・依存検査](../Verification/LocalBranchResolutionAudit.lean)。
