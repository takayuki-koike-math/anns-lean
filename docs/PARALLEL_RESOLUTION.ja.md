# III.2.72　次元の上限を外した正規交差の解消

ANNS v1.2 p.442。被約複素空間の各特異点が、ある開近傍で正規交差超曲面として閉埋め込みできるとします。周囲の多様体は近傍ごとに異なってよく、枝の大域的な標識も次元・枝数の一様な上限も要りません。[無標識な局所表示](../ANNS/ChapterIII/ParallelLocalModel.lean) から次のように適用します。

```lean
import ANNS.ChapterIII.ParallelResolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
#check LocalModel
#check unlabelled_2_72
#check Resolved.input
#check normal_crossing
#check hypersurface
#check near_set
#check Family.resolve_iff
#check dimension_iff
```

* `Resolved` は非特異な複素空間からの固有修正を与えます。正則部分の上で同型となり、特異集合の全逆像は単純正規交差です。滑らかな閉中心のブローアップ列は相対コンパクトな開集合の上では有限段を除いて同型になります。[証明](../ANNS/ChapterIII/ParallelNormalCrossing.lean) では次元が局所定数であることから次元ごとに分け、各部分で [有限段の解消](LOCAL_BRANCH_RESOLUTION.ja.md) を使います。空間全体について有限長とは主張しません。
* [開閉分割による判定](../ANNS/ChapterIII/ParallelFibreCriterion.lean) は正規交差以外でも使えます。任意の可算な開閉分割に対し、全体にこの解消があることと各部分にあることが同値です。[塔の直和](../ANNS/ChapterIII/ParallelTower.lean) の局所有限性には、コンパクト集合と交わる成分が有限個であることを使います。
* [特異集合だけに仮定する有限段の結果](../ANNS/ChapterIII/LocalCrossingSingular.lean) も利用できます。`near_set` は指定した集合に属する特異点だけで局所表示を仮定し、集合の開近傍の解消を与えます。

旧入力への反例と[特異集合がコンパクトな場合の有限解消](RESOLUTION.ja.md)も参照してください。Oka 第262–266分冊の27本を採用しました。[利用例37件](../Examples/ParallelResolution.lean) と [公理・依存検査](../Verification/ParallelResolutionAudit.lean)。
