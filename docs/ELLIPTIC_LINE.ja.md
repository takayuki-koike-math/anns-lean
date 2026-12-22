# IV.6.14　楕円曲線上の直線束の零切断と形式原理

[English](ELLIPTIC_LINE.md) · [判定と応用](../Examples/EllipticLine.lean) · [核に入る直線束の例](../Examples/EllipticLineWitness.lean) · [上田理論](UEDA.ja.md) · [式 (288)](JET_SERIES.ja.md) · [式 (289)](FLAT_BOUNDS.ja.md)

楕円曲線 $Y$ 上のユニタリ平坦正則直線束 $F\to Y$ を取り、全空間の被約な零切断 $Z$ に沿う近傍を考えます。[系 IV.6.14（本文656頁）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=674) は、この近傍で直線束の形式原理（FPLB）が成立する条件を与えます。FPLB とは、$Z$ の近傍の任意の正則直線束について、$Z$ に沿う形式完備化で自明なら、近傍を縮めて正則に自明になるという性質です。

```lean
import ANNSUedaBridge.EllipticPrinciple

open ANNS.ChapterIV.JetTopology.LinearTube

#check LinearModel.corollary_6_14
#check LinearModel.hausdorff
#check LinearModel.cohomology
#check finite_criterion
```

## 判定表

$H^1$ は**零切断全体に沿う正則関数の芽の層**の1次コホモロジーです。自然な局所凸位相を入れます。[`LinearModel.cohomology`](../ANNSUedaBridge/EllipticPrinciple.lean) は半径を縮める円板束のコホモロジーの帰納極限との線形同相を与えます。形式原理の定義は [`Line.FPLB`](../ANNSUedaBridge/FormalLineClass.lean) です。

| $F$ の類 | FPLB | $H^1$ の Hausdorff 性 | $H^1$ の次元 |
|---|---|---|---|
| 有限位数（自明な場合も含む） | 成立 | 成立 | 無限 |
| 無限位数で $\alpha(F)>0$ | 成立 | 成立 | 1 |
| 無限位数で $\alpha(F)=0$ | 不成立 | 不成立 | 無限 |

[`line P`](../ANNS/ChapterIII/FiberLineClass.lean) は $F$ の Picard 群における類を加法表記したものです。有限位数は `IsOfFinAddOrder (line P)` と書きます。無限位数の類に対応するユニタリ指標を $c$ とすると、[`alpha P h`](../ANNS/ChapterIII/FiberLineRate.lean) は[ユニタリな距離](../ANNS/ChapterIII/FiberIntrinsicRate.lean)に関する $\operatorname{dist}(0,nc)^{1/n}$ の下極限です。3通りの場合分けは[円板束の帰納極限の計算](../ANNSUedaBridge/GermTrichotomy.lean)で得られます。

[最初の用例](../Examples/EllipticLine.lean)は2通りの判定を合わせて、FPLB と $H^1$ の Hausdorff 性の同値を示します。二つ目では [`finite_criterion`](../ANNSUedaBridge/LinearGermCriterion.lean) も使い、FPLB が成立するとき、$H^1$ が無限次元であることと $F$ が有限位数であることが同値だと示します。

## 必要なデータ

呼び出しは `LinearModel.corollary_6_14 P b h l k g` または `LinearModel.hausdorff P b h l k g` です。`LinearModel` の完全名は `ANNS.ChapterIV.JetTopology.LinearTube.LinearModel` です。

| 引数 | 内容 |
|---|---|
| `P : HolBundle.Presentation B V 1` | [直線束の表示](../ANNS/ChapterIII/BundlePresentation.lean)。各ファイバーの複素線形構造、全空間の位相・アトラス、正則でファイバーごとに線形な局所自明化を使います。添字型 `P.I` は有限です。 |
| `b : B.Pure 1` | 底空間 `X`（曲線 $Y$）の複素次元は1。コンパクト、連結、Hausdorff、第2可算を仮定します。 |
| `h : P.IsUnitaryFlat` | [遷移関数](../ANNS/ChapterIII/UnitaryPresentation.lean)は局所定数でユニタリです。 |
| `l : PlaneCover P` | 局所自明化の各開集合は複素平面に正則に埋め込めます。1次元の座標近傍に含まれるときは [`PlaneOpen.of_chart`](../ANNS/ChapterIII/FiberPlaneOpen.lean) が使えます。 |
| `k : Elliptic.CanonicalZero b` | 底の標準束の類は零です。[`canonical_of_translations`](../ANNS/ChapterIII/FiberCanonicalCharts.lean) または [`curveCanonical`](../ANNS/ChapterIII/FiberEllipticCurve.lean) が使える場合があります。 |
| `g : Good P.U` | [同じ被覆](../ANNS/ChapterII/TopologicalComparisonCochains.lean)について、空でない有限交叉がすべて可縮です。 |

被覆の二つの条件は、呼び出し側で同じ表示に対して用意します。全空間の複素曲面構造との整合性、[零切断の滑らかさと被約性](../ANNSUedaBridge/RegularZeroSection.lean)、[ファイバーのスカラー倍の正則性](../ANNSUedaBridge/LineBundleDilation.lean)は証明に含まれます。

## 無限位数で $\alpha(F)=0$ の場合

```lean
import ANNSUedaBridge.AsymptoticPicard

#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.asymptotically_zero
```

[反例を取り出す用例](../Examples/EllipticLineWitness.lean)では、`FiberExpansion.Line.represents h` で遷移コサイクルを用意します。[式 (245) の類](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=572)を[指数写像に通す](../ANNSUedaBridge/AsymptoticPicard.lean)と、形式完備化とすべての有限次近傍で自明でありながら、零切断全体を含むどの開近傍でも正則に非自明な一つの直線束が得られます。あらかじめ法束の全空間という線形モデルを取っていても起きる現象です。この方向では `CanonicalZero` を渡す必要はありません。

原文では[例 IV.1.44](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=624)、[命題 IV.3.3](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=642) の1次の場合、[系 IV.6.12 と式 (307)](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=672) を使います。有限位数の場合には FPLB が成立しても、[式 (288) の写像](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=643)は単射で全射ではありません。FPLB は形式的な制限写像の核に関する主張で、指定したすべての形式的コホモロジー類の収束までは含みません。
