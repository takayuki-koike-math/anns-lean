# III.2.71–72　単項式イデアルと単純正規交差する成分の分離

ANNS v1.2、pp.441–442。任意次元の複素多様体で、有限標識の族 `Boundary D` を用います。各点を通る成分は局所的に相異なる座標超平面に同時表示できるとします。

```lean
import ANNS.ChapterIII.MonomialSeparation
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
#check Boundary.ideal_coherent
#check Boundary.resolution
#check chart_2_71
#check coordinate_powers
#check Separation.singular_eq
#check Separation.finite_bound
#check Separation.resolve_selected
#check Separation.resolve_simple
```

## III.2.71 と式 (168)

標識は有限個ですが、単項式は無限個あっても構いません。各単項式に対し、成分の消滅イデアルを指定された指数で掛けます。この和で定めるイデアル層は連接です。Dickson の補題で有限個に帰着し、項が空でなければ [共通のブローアップ列](MONOMIAL_PRINCIPALIZATION.ja.md) による主化を適用します。

既存の局所有限生成イデアルに対しては、`chart_2_71` に共通の開座標と指数表を与え、指定集合 K の各点で茎がその単項式で生成されることを示せば十分です。ある開近傍上で対数的解消を得て、式 (168) の有効 Cartier 因子の一意性と単純正規交差性まで得られます。同じ正整数 d による座標関数の d 乗の族なら、`coordinate_powers` は該当する座標平面に沿う一回のブローアップでの主化を与えます。

## III.2.72

`Separation.resolve_simple` は、有限部分族 A の被約な和 `unionSpace D A` の解消を与えます。中心は各段で特異集合の中の滑らかな閉部分空間です。成分の交差を一つ選んでブローアップし、なお交わる組の数を減らします。段数は最大で A の要素数から二つを選ぶ組の数です。コンパクト性は使いません。

最終空間が多様体になること、特異集合の外で同型な固有改変であること、特異集合の全逆像の単純正規交差性を結論に含めました。`resolve_selected` では、全逆像の成分の標識も得られます。

任意の連接イデアルをこの形に単項式化する手順や、一般の被約複素空間の特異点解消は引き続き別の課題です。

Oka 第254–256分冊の29本を採用しました。[利用例17件](../Examples/MonomialSeparation.lean) と [公理・依存検査](../Verification/MonomialSeparationAudit.lean)。
