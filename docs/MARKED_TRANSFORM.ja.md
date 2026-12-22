# III.2.71　制御変換と微分イデアルによる中心の判定

ANNS v1.2 p.442。複素多様体上の局所有限生成なイデアル層 I を扱います。ここで重み n は非負整数です。滑らかな閉解析集合 Z を指定したときに、Z を中心として使えるかどうかと、一段のブローアップ後に例外因子を取り除く操作を証明しました。

```lean
import ANNS.ChapterIII.MarkedTransform
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
#check centre_iff
#check derivative_coherent
#check analytic_locus
#check linear_member
#check derivative_open
#check derivative_along
#check AlongCenter.factors
#check AlongCenter.square
#check FiniteIdeal.up_mul
#check FiniteIdeal.up_sup
#check FiniteIdeal.up_pow
```

* [例外因子の冪による除法](../ANNS/ChapterIII/MarkedFactor.lean) は可逆イデアル J を用い、I ⊆ Jⁿ から I = Jⁿ F を満たす商 F を一意に構成します。これを [ブローアップ](../ANNS/ChapterIII/MarkedControl.lean) に適用すると、制御変換の茎での式、連接性、開制限との両立、[積・同じ重みの和・冪](../ANNS/ChapterIII/MarkedArithmetic.lean) の公式が得られます。
* [微分による判定](../ANNS/ChapterIII/MarkedPowerTest.lean) は、イデアルの有限個の生成元とそれに双対な導分がある場合、k 回までの微分後に冪 n+1 に入ることと元が冪 n+1+k に入ることを同値にします。複素多様体の正則局所座標から必要な導分を作ります。[次数の軌跡](../ANNS/ChapterIII/MarkedCosupport.lean) は解析的です。Z の各点で次数が n 以上であることと、すべての茎で I ⊆ I(Z)ⁿ であることは同値です。次数がちょうど n+1 の点では [n 階までの微分イデアルに一次の元](../ANNS/ChapterIII/MarkedJetMaps.lean) が存在します。

一般のイデアルについて、許容中心を選ぶ手順と主イデアル化までの停止は残ります。Oka 第267–270分冊の25本、[利用例30件](../Examples/MarkedTransform.lean)、[公理と依存関係の検査](../Verification/MarkedTransformAudit.lean) を収録しました。
