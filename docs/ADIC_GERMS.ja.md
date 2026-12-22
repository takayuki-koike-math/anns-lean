# 第IV章　正則関数の芽、形式単元、上田の可逆層

[English](ADIC_GERMS.md) · [直線束の形式原理](FORMAL_PRINCIPLE.ja.md) · [上田理論](UEDA.ja.md) · [ANNS 本文616–617頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=634) · [648–649頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=666)

## IV.2.20　すべての係数に共通の近傍を取れるか

複素平面の点 $c$ での正則関数の芽の環を $\mathcal O_c$ とします。$U\mapsto \mathcal O(U)[[w]]$ の茎から $\mathcal O_c[[w]]$ への写像は単射です。形式級数がその像に入ることと、全係数の正則な代表を一つの共通の近傍上で取れることは同値です。

$c=0$ で次の形式級数を考えます。

$$
\sum_{k\ge 1} \frac{w^k}{1-kz}.
$$

有限個の係数ごとに共通の近傍を取れますが、極 $1/k$ が原点に近づくため、全係数に共通の近傍はありません。したがって[この写像](../ANNSUedaBridge/AdicHolCounterexample.lean)は全射ではありません。一方、[茎を $w$ 進完備化](../ANNSUedaBridge/AdicHolCompletion.lean)すれば、芽を係数とする形式級数環全体を得ます。

[$\mathbb C^2$ の直線 $w=0$ に沿う完備化](JET_LIMIT.ja.md)では、この二つの環を二変数の正則関数から導きます。係数の比較には `CommonDomain.remark_2_20`、完備化層の茎から局所環の完備化への自然な写像には `Cylinder.Plane.remark_2_20` が使えます。

```lean
import ANNSUedaBridge.FiniteJetPlaneExample
import ANNSUedaBridge.AdicCoordinate
import ANNSUedaBridge.AdicHolCompletion
import ANNSUedaBridge.AdicStalkPoint

open ANNS.ChapterIV.JetTopology

#check CommonDomain.remark_2_20
#check Cylinder.Plane.remark_2_20
#check CommonDomain.common_iff
#check CommonDomain.completion
#check FormalPrinciple.Change.Model.isolatedEquiv
#check AnalyticLine.example_2_22
#check AnalyticLine.example_2_24
#check AnalyticLine.finite_iso_iff
```

## IV.2.22–24　有限次近傍と完備化

[IV.2.23](FORMAL_PRINCIPLE.ja.md) では同じ台をもつ連接イデアルについて完備化した層を比較します。中心の孤立点では [`isolatedEquiv`](../ANNSUedaBridge/AdicStalkPoint.lean) により、完備化した層の茎と局所環の完備化を同一視できます。

[IV.2.24](../Examples/HolomorphicJets.lean) では有限段に残る情報を調べます。$c$ で消える局所座標 $w$ をとり、定義イデアルを $(w^{k+1})$ とすると、0 から数えて第 $n$ 段で使う商は $(w^{(k+1)(n+1)})$ による商です。二つの商が環として同型になる必要十分条件は、この指数が等しいことです。特に $(w)$ と $(w^2)$ では、同じ段の商はどの段でも同型になりません。Taylor 展開を使えば完備化はどちらも $\mathbb C[[w]]$ と同型になります。拡張イデアルには異なる重複度が残ります。

## IV.6.4　発散する形式単元

$\sum_{n\ge 0} n!\,w^n$ は定数項が 1 で、収束点は原点だけです。[IV.2.22](../ANNSUedaBridge/AdicUnitLifts.lean) では各有限段で正則局所環の単元に持ち上がり、すべての段を一度に実現する正則関数の芽が存在しないことを示します。[IV.6.4](../ANNSUedaBridge/FormalFactorialRadius.lean) ではこの例と、複素多様体の一点の近傍での可逆層の自明性を扱います。近傍で正則な枠が存在しても、指定した形式枠が収束するとは限りません。

```lean
import ANNSUedaBridge.FormalFactorialRadius
import ANNSUedaBridge.UedaReducedDivisor
import ANNSUedaBridge.UedaUnitaryCriterion

open ANNS.ChapterIV.JetTopology

#check LinearTube.PowerGerm.example_6_4
#check LinearTube.PowerGerm.summable_factorial_iff
#check ComparisonLine.ueda_sheaf
#check ComparisonLine.definition_6_5
#check ComparisonLine.decomposition
#check ComparisonLine.ueda_trivial_iff
```

## IV.6.5　上田の可逆層

複素空間の射 $f:T\to R$ は点集合上単射で、$T$ はコンパクトとします。$R$ 上の可逆層 $L$ を $T$ に引き戻すとユニタリ平坦になると仮定します。[`ueda_sheaf`](../ANNSUedaBridge/UedaComparisonTheorem.lean) に非特異性や次元の仮定は不要です。

1. $T$ への制限のユニタリ平坦な延長 $A$ を、$T$ の像の近傍に取ります。
2. 共通の近傍で $L\otimes A^\vee$ を作ります。[式 (301)](../ANNSUedaBridge/UedaTensorFormula.lean) は $T$ への引き戻しが自明であることを与えます。
3. 延長を変えても中心全体を含む近傍に縮めれば互いに同型となるので、近傍の Picard 群の帰納極限で類が定まります。

[`definition_6_5`](../ANNSUedaBridge/UedaInvertibleClass.lean) は、制限がユニタリ平坦となる直線束の類の芽を定義域とする群準同型です。[`decomposition`](../ANNSUedaBridge/UedaComparisonSplitting.lean) はこの群を制限の核と $T$ 上のユニタリ平坦な類の群の直積に分解します。[`ueda_trivial_iff`](../ANNSUedaBridge/UedaUnitaryCriterion.lean) により、こうしてできた上田の可逆層の類が零となることと、近傍を縮めると $L$ がユニタリ平坦になることは同値です。これらの群に関する結果は分離性 `[T3Space R.space]` を使います。引数の順序と、曲面内の滑らかな曲線の法束を扱う例は[Lean の用例](../Examples/UedaComparison.lean)にあります。
