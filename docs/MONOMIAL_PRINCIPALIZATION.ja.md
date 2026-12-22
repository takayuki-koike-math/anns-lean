# III.2.71　単項式イデアルに対する対数的解消

ANNS v1.2, pp.441–442。有限個の標識をもつ単純正規交差の族に関して、全点共通の指数で単項式表示できるイデアルを扱います。複素多様体の次元に制限はなく、底空間のコンパクト性も使いません。

```lean
import ANNS.ChapterIII.MonomialPrincipalization
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
#check Boundary
#check Presented
#check finite_schedule
#check Schedule.execute
#check Presented.resolve
#check Presented.uniform
#check monomial_2_71
```

## 仮定の読み方

* `Boundary D` は各点を通る成分を局所的に相異なる座標超平面で同時表示します。標識ごとに空集合や互いに離れた複数の部分を許します。
* I は局所有限生成とします。`Presented I D w` は各点で I の茎が、枝の消滅イデアルを `w t i` 乗して全標識 i について積をとったものの、有限非空な t の族にわたる和であることを表します。点を通らない枝は単位イデアルを寄与します。

## 得られる結論

`Presented.resolve` は空間全体での対数的解消を与えます。`monomial_2_71` は任意の集合 K の開近傍上で、式 (168) に対応する一意な有効 Cartier 因子と付随する Weil 因子の単純正規交差性まで返します。`Presented.uniform` は一つの有限な手順が全開制限に共通に使えることを示します。開制限の際に中心が空になる段も数えます。

まず `finite_schedule` で指数と交わりのデータから有限な手順を得ます。中心は常にイデアルの台に含まれます。`Boundary.next` は滑らかな中心のブローアップを行い、例外因子と狭義変換の族を更新します。`Presented.up` は重複度を含む各単項式の引き戻しを計算します。`Schedule.execute` がこれを反復し、最後は各点で最小の単項式を取ります。

一般の連接イデアルで、どの連結成分でも恒等的に零でなければ、[`Marked.theorem_2_71`](LOG_RESOLUTIONS.ja.md) がコンパクト集合の近傍で主化を与えます。全点で共通の単項式表示は要求しません。[滑らかな中心](SMOOTH_CENTER_GEOMETRY.ja.md)と[曲面](SURFACE_RESOLUTION.ja.md)の場合も参照してください。

[利用例26件](../Examples/MonomialPrincipalization.lean)と[公理・依存検査](../Verification/MonomialPrincipalizationAudit.lean)を参照してください。
