# III.2.72　特異集合の近傍での有限解消と定常な塔

ANNS v1.2、p.442。被約複素空間 R の特異集合全体を含む開部分 U について、d 段以下の解消が存在することは U と R で同値です。`neighbourhood_iff` の d は両辺で共通です。開制限では空の中心が現れることがあります。

```lean
import ANNS.ChapterIII.NeighborhoodResolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
#check neighbourhood_iff
#check near_2_72
#check remark_2_72
#check coordinates_2_72
#check finite_iff
```

[単純正規交差の分離](MONOMIAL_SEPARATION.ja.md) を U に適用します。U が閉埋め込みによって有限標識の族のうち選んだ A 成分の被約な和となる場合、`near_2_72` は全空間上で高々 A(A−1)/2 段の解消を与えます。全空間上に同じ座標を指定する必要はありません。U に一つの共通の表示を与えることは仮定です。

`Desingularizes R d` の出力には滑らかな固有改変、正則部分上の同型、特異集合を中心の制約とする有限列、全逆像の単純正規交差性が含まれます。塔に直すと途中から定常で、任意の開集合で非同型の段が有限です。一般の局所有限な塔の構成は残ります。

Oka 第257分冊の4本を採用しました。[利用例6件](../Examples/NeighborhoodResolution.lean) と [公理・依存検査](../Verification/NeighborhoodResolutionAudit.lean)。
