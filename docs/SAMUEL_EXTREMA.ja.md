# III.2.72　ジェットの次元列の極値と狭義変換の飽和

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelExtrema
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
#check Realized.induction
#check ranks_pull
#check order_at
#check lower_ranks
#check minimum
#check lower_open
#check upper_closed
#check Lifts.scaled_mem
#check StrictData.saturated
#check StrictData.blow
```

ANNS v1.2 p.442 の注意 III.2.72。[有限ジェットの計算](SAMUEL_JET_COMPARISON.ja.md) を複素多様体上の有限生成イデアル層に適用しました。ここで比較する量はイデアルの像の次元です。商環の次元を使うときとは不等号の向きに注意してください。

* [次元列に関する帰納法](../ANNS/ChapterIII/SamuelLexicalInduction.lean) は、変数の個数を固定し、初項の図式で実現できる次元列を対象にします。辞書式順序で真に大きくなる無限列が存在しないことを使います。
* [開制限との両立](../ANNS/ChapterIII/SamuelMapGeometry.lean) により、各点の茎で定義した次元列を座標近傍で計算できます。`order_at` は k 次の項が 0 となることと位数が k+1 以上であることの同値です。
* [小行列式による下半連続性](../ANNS/ChapterIII/SamuelMinorLower.lean) と同じ次元の局所表示から、空でないコンパクト集合上で辞書式最小の列を実現する点を得ます。各次数の最小値を別々にとる操作とは区別しています。
* [微分の持ち上げ](../ANNS/ChapterIII/SamuelTransportLift.lean) には `LogLift` の仮定があります。[飽和](../ANNS/ChapterIII/SamuelSaturationData.lean) は累積した例外因子の局所生成元で計算します。[ブローアップ](../ANNS/ChapterIII/SamuelSaturationBlow.lean) で全変換・被約狭義変換・例外因子の関係が保たれます。

[利用例](../Examples/SamuelExtrema.lean) と [依存検査](../Verification/SamuelExtremaAudit.lean) を収めました。これら単独では不変な中心の選択と大域的な解消の構成は完結しません。
