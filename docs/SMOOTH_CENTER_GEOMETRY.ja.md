# III.2.71–72　滑らかな中心のブローアップと主化

ANNS v1.2, pp.441–442。多様体上で滑らかな中心に沿ってブローアップすると、全空間は多様体で、中心の全逆像は滑らかな純余次元 1 の単純正規交差集合です。台が滑らかなイデアルについては、重複度に関する局所条件から式 (168) を含む対数的解消を構成できます。

```lean
import ANNS.ChapterIII.SmoothCenterGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
#check Adapted.codimension
#check RegularCenter.step
#check RegularCenter.universal
#check RegularCenter.total_ideal
#check RegularCenter.transform
#check RegularCenter.smooth_2_71
#check RegularCenter.radical_neighborhood
#check RegularCenter.tower_at
```

## III.2.71 で確認する条件

`RegularCenter.smooth_2_71` は多様体上の連接イデアル I と集合 K を取ります。I はどの連結成分でも恒等的に零でないとし、単位イデアルにならない集合を S とします。K と S の交わりの各点 x で S が滑らかで、ある自然数 m に対して `Test I S x m` が成立すると仮定します。K のコンパクト性や m の一様性は不要です。

局所環で I の茎を D、S の消滅イデアルの茎を P、極大イデアルを 𝔪 とします。`Test` は以下の一方が成立するという条件です。

* `Reduces` は D ⊆ Pᵐ と、ある r について Pᵐ⁺ʳ ⊆ DPʳ が成立することです。D が Pᵐ なら `Test.power` を使えます。
* `Initial` は D ⊆ Pᵐ かつ、P のある有限生成系に関して、代入すると D + 𝔪Pᵐ に入る m 次斉次式の族が、係数を剰余体に落とすと非零の共通零点をもたないことです。`Initial.powers` で各生成元の m 乗を調べるだけで済む場合があります。

この条件のもと、K のある開近傍で台に沿う一段のブローアップを取り、イデアルの拡張が一意な有効 Cartier 因子を与え、対応する Weil 因子が単純正規交差になることを示します。`RegularCenter.transform` は各点で拡張イデアルの茎が中心の逆像の消滅イデアルの m 乗に等しいことを述べます。根基イデアルの茎の場合は `radical_neighborhood` が零点定理を用いて条件を確かめます。

## 使った幾何

`RegularCenter.model_squares` で適合座標の全逆像を、点のブローアップと自由座標の積の開部分と比較します。局所的な次元・滑らかさ、例外集合の性質、中心のイデアルの茎に関する結論をこの比較から得ます。`tower_at` は局所有限な塔が既に与えられれば、もとの滑らかな点の上で次元と多様体性を保つという定理です。一般の特異空間で塔を選び、以前の例外因子を合わせて単純正規交差にする問題は残ります。

Oka 第246–249分冊の38本を収録。[利用例23件](../Examples/SmoothCenterGeometry.lean)、[公理および依存検査](../Verification/SmoothCenterGeometryAudit.lean)、[普遍ブローアップ](UNIVERSAL_BLOWUP.ja.md)、[曲面の主化](SURFACE_RESOLUTION.ja.md)。
