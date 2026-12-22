# III.2.71　Giraud の補題と局所的な最大接触超曲面の存在

ANNS v1.2 p.442 の主イデアル化に向けた部分結果です。複素多様体上で局所有限生成イデアル層を扱います。[制御変換と次数による判定](MARKED_TRANSFORM.ja.md) に続きます。

```lean
import ANNS.ChapterIII.MarkedContactTheorem
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
#check maximum_near
#check FiniteIdeal.locus_mix
#check FiniteIdeal.up_mix
#check AlongCenter.giraud
#check MaximalOrder.transform
#check transformed_order
#check Route.Follow.giraud
#check Route.Follow.steps
#check maximal_contact
#check Route.Follow.hypersurface
#check strict_equation
```

* [最大次数](../ANNS/ChapterIII/MarkedMaximum.lean) は非空コンパクト集合の各点でイデアルの茎が零でなければ達成され、近傍でもその上界を保ちます。[異なる正の重み](../ANNS/ChapterIII/MarkedMix.lean) n, m を持つ二条件は Aᵐ+Bⁿ と重み nm で同時に追跡できます。
* [Giraud の補題](../ANNS/ChapterIII/MarkedGiraud.lean) は、滑らかな中心が次数 k+d 以上の集合に含まれるとき、d 階までの微分イデアルの重み k の制御変換が、重み k+d の制御変換の d 階までの微分イデアルに含まれるという主張です。k, d は零も許します。[例外因子に沿う次数](../ANNS/ChapterIII/MarkedExceptionalOrder.lean) と合わせ、上界の保存と [許容列に沿う接触条件の保存](../ANNS/ChapterIII/MarkedPersistence.lean) を導いています。
* [局所的な最大接触](../ANNS/ChapterIII/MarkedMaximalContact.lean) は正の有限次数 n を取る点の開近傍で成り立ちます。次数 n 以上の集合を含む滑らかな余次元 1 の超曲面を取り、開制限と許容ブローアップの列を施した後も、[狭義変換](../ANNS/ChapterIII/MarkedStrictEquation.lean) が滑らかで、変換後の次数 n 以上の集合を含むことを示します。

一般の場合の低次元への帰着、各近傍での選択の整合、例外因子の管理、停止は残ります。Oka 第271–274分冊の28本、[利用例32件](../Examples/MarkedContactTheorem.lean)、[公理と依存関係の検査](../Verification/MarkedContactTheoremAudit.lean) を収録しました。
