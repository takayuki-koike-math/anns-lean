# III.2.71–72　局所有限生成イデアルの普遍ブローアップ

ANNS v1.2, pp.441–442。被約複素空間上のイデアル `I` が局所有限生成で、単位イデアルになる部分が稠密なら、固有改変であってブローアップの普遍性をもつ射が存在します。大域生成、各点の生成元の個数の一様な上界、コンパクト性、次元の上限を仮定しません。

```lean
import ANNS.ChapterIII.GluedBlowupIdeal
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
#check Gluing.existence
#check Gluing.center
#check Gluing.stage
#check Gluing.singular_step
#check Gluing.support_step
#check Product.Admits.pull
#check Product.exists_data
```

| 使いたい場面 | 入口 |
|---|---|
| 指定されたイデアルのブローアップ | `Gluing.existence` から `Product.Admits` を分解し、射、固有改変、普遍性を取り出す |
| 稠密な補集合をもつ解析的部分集合 | `Gluing.center` により消滅イデアルに適用 |
| 滑らかな中心を指定した一段 | `Gluing.stage`。中心が特異集合に含まれれば `Gluing.singular_step` |
| III.2.71 の台の中にある滑らかな中心 | `Gluing.support_step` でその中心に沿う一段 |
| 引き戻したイデアルが単位となる開集合が稠密 | `Product.Admits.pull`。グラフの厳密変換を使う |

被約空間どうしの解析的な積を作り、積への射の一意性を非被約な試験空間に対しても示します。各近傍の生成元が与えるグラフを使って点のブローアップに帰着し、異なる選択を普遍性から得られる同型で比較します。局所構成の重なりと三重交差で構造層を含めて照合し、mathlib の局所環付き空間の貼り合わせを使います。得られた全空間の Hausdorff 性、第二可算性、被約性、射の固有性、可逆性と普遍性を順に確認します。

複素多様体上でどの連結成分でも恒等的に零でない連接イデアルには、[コンパクト集合の近傍での主化](LOG_RESOLUTIONS.ja.md)があります。一般の被約複素空間を滑らかにする局所有限な列の存在には[外部入力](DESINGULARIZATION.ja.md)が残ります。[滑らかな曲面上の主化](SURFACE_RESOLUTION.ja.md)と[被約曲線の解消塔](CURVE_RESOLUTION_TOWER.ja.md)では点ブローアップによる構成も使えます。

[利用例14件](../Examples/UniversalBlowup.lean)と[公理および依存検査](../Verification/UniversalBlowupAudit.lean)を参照してください。
