# 楕円曲線の懸垂と上田型

[English](SUSPENSION.md) · [曲線の上田理論](UEDA.ja.md) · [Lean の使用例](../Examples/UedaSuspension.lean)

原点を固定する正則な芽 $f$ の乗数を $\mu=f'(0)\ne0$ とします。
[ANNS 式 (309)、657 頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=675)
の懸垂では、指定した二つの生成元のホロノミーが恒等写像と $f$ になります。
$\mu$ が有限位数なら、$\mu^q=1$ となる**任意の正整数** $q$ を選び、
$f^{\circ q}(w)-w$ の最初の非零項から上田型を判定できます。

```lean
import ANNSUedaBridge.FrameReturn
import ANNSUedaBridge.QuadraticSuspension

open ANNS.ChapterIV.Suspension ANNS.ChapterIV.SmoothCurve

example (S : Data) (hu : ‖S.μ‖ = 1) {q : ℕ} (hq : 0 < q)
    (hp : NormalPower S.smooth S.compact q) (m : ℕ) :
    FiniteType S.center m ↔
      analyticOrderAt (fun z => (S.f : ℂ → ℂ)^[q] z - z) (0 : ℂ) = ↑(m+1) :=
  S.exact_iff_return hq ((S.power_iff hu q).mp hp) m
```

この例だけなら `FrameReturn` で足ります。`QuadraticSuspension` は後述する乗数 $-1$ の二次式に使います。
一般の滑らかな曲線についての V.3.4 は、[半正値計量の使用例](../Examples/UedaJetMetric.lean)で
`ANNSUedaBridge.JetClassesMetric` を直接 import しています。

## 懸垂の構成と法束の同定

[`suspension_309`](../ANNSUedaBridge/AnnularSuspension.lean) に
$|a|>1$、`AnalyticAt ℂ f 0`、`f 0 = 0`、`deriv f 0 ≠ 0` を与えると
`∃ S : Data, Marked S a f` が得られます。`Marked` には、環状領域の比、芽の代表、
射影と零切断の合成が恒等写像になること、二つの基本閉路とそのホロノミー、第一 Chern 類の消滅、
中心がコンパクトな葉であること、十分小さい幅での貼り合わせの条件が入っています。
構成に使うのは原点の近くの代表とその局所逆です。

加法表示では周期を $1,\tau$、$\operatorname{Im}\tau>0$ とし、$a=\exp(-2\pi i\tau)$ と取ります。
乗法表示で重なりの成分 $B_-$ では同じ代表を使い、$B_+$ ではもう一方のチャートで
$(\zeta/a,f(w))$ を使います。この向きで正の $\tau$ 方向のホロノミーが $f$ になります。

| `S : ANNS.ChapterIV.Suspension.Data` から調べたいこと | 利用する宣言 |
| --- | --- |
| 重なりの二成分での貼り合わせとホロノミー | [`S.annular_charts`](../ANNSUeda/Suspension/AnnularCover.lean) と [`S.holonomy_generators`](../ANNSUeda/Suspension/GeneratorBasis.lean) |
| 法束の座標変換 | [`S.normal_derivative`](../ANNSUeda/Suspension/NormalGauge.lean) が横断方向の微分との一致を与えます。乗数がユニタリな場合は `S.normal_frame_inverse` で枠の変換がその逆数になることも確認できます。 |
| $c_1(N)$ の計算 | [`S.normal_chern`](../ANNSUeda/Suspension/NormalChern.lean) は三角形分割を仮定せずに 0 を与えます。次数を計算する `S.normal_degree` には三角形分割、頂点の全順序、向きを与えます。 |
| $\lvert\mu\rvert=1$ のときの $N^q$ の正則な自明性 | [`S.power_iff`](../ANNSUeda/Suspension/ExactOrder.lean) が $N^q\simeq\mathcal O\iff\mu^q=1$ を、`S.exponent_eq` が法束の位数と `orderOf S.μ` の一致を与えます。 |

[IV.7.1](../ANNSUeda/Suspension/Proposition71.lean) は周期 $\tau$ を共通に取った二つの懸垂について、
底空間上で葉層を保つ同型の存在と正則な芽の共役の同値を述べます。
`S` から `T` への写像なら、共役の式は $T.f\circ h=h\circ S.f$ です。
[IV.7.2](../ANNSUeda/Suspension/Proposition72.lean) でいう正則管状近傍は、
指定した零切断を固定する線形モデルとの双正則同型の芽です。射影や葉層を保つことは要求しません。
**乗数が非零なら**、この近傍の存在、芽の線形化可能性、近傍上での上田可逆層の自明性は同値です。

## 二つの二次式

**有限型 2 の例**　$f(w)=-w+bw^2$、$b\ne0$ とすると
$f^{\circ 2}(w)-w=w^3(-2b^2+b^3w)$ です。
[`suspension_309_quadratic`](../ANNSUedaBridge/QuadraticSuspension.lean) は、
この差の消滅次数が 3、法束の位数が 2、上田型が 2 の懸垂を与えます。
`r : S.UedaAt 2` の `r.normalized` から、曲線の外で滑らかで強多重劣調和な関数が得られます。
この同じ関数が、局所的に定義関数 $w$ を適切に取ると $|w|^{-4}u$ と書けます。
係数 $u$ は滑らかで正、曲線上では 1 です。

一般に [`S.exact_iff_return` と `S.infinite_iff_return`](../ANNSUeda/Suspension/ReturnOrder.lean)
では $f^{\circ q}-\mathrm{id}$ の消滅次数を `S.returnOrder q` で表します。
$m+1$ なら有限型 $m$、`⊤` なら $q$ 回反復が恒等芽であり無限型です。
有限型のとき $m$ を割り切るのは $\mu$ の位数です。$q$ にはその任意の正の倍数を使えます。
[`S.ueda_iff_order`](../ANNSUedaBridge/ReturnSuspension.lean) から同じ $m$ で
[V.4.6](UEDA.ja.md) の結論を使えます。任意の指数 $a>m$ に対する存在と、
ある $0<b<m$ で増大度が $o(|w|^{-b})$ の多重劣調和関数の近傍での定数性が含まれます。

**クラス γ の例**　$f(w)=e^{2\pi i\theta}w+w^2$ について
`θ ∈ ANNS.ChapterIII.SmallCycles.universal` とします。この集合は非可算な残余集合です。
[`Data.quadratic_formal`](../ANNSUedaBridge/FormalModelExample.lean) は、
コンパクトな葉が中心に集積し、全ての次数の無限小近傍が線形モデルのものと整合的に同型になる例を与えます。
法束は無限位数です。正則管状近傍は存在しません。上田可逆層の類が
式 (305) の核の非自明な元となり、直線束の形式原理が破れます。

## 次数と Cremer 条件の定数を固定して使う

原点を固定し乗数が無理回転である次数 $d\ge2$ のモニック多項式を一つ取ります。
ある $A>1$ について強い Cremer 条件 (256) が成立すれば、
[`ANNS.ChapterIV.Suspension.Data.remark_4_7_4_fixed`](../ANNSUedaBridge/FixedCremer.lean)
を使えます。次数 $d$ と定数 $A$ を最初の二つの引数として渡します。

```lean
import ANNSUedaBridge.FixedCremer

open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension

example (d : ℕ) (A : ℝ) {τ μ : ℂ} (hτ : 0 < τ.im) {P : Polynomial ℂ}
    (hp : Normalized P d μ) (hu : ‖μ‖ = 1) (hm : Aperiodic μ)
    (ha : 1 < A) (hc : Cremer d A μ) :
    ∃ S : Data, S.τ = τ ∧ S.μ = μ ∧ (S.f : ℂ → ℂ) = value P ∧ S.FormalExample :=
  Data.remark_4_7_4_fixed d A hτ hp hu hm ha hc
```

[小周期軌道の使用例](../Examples/UedaSmallCycles.lean)では構成の各段階を確認できます。
[III.3.14–15](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=586) から、
最小周期が無限大に発散して軌道全体が原点に近づく周期軌道列の存在と、条件を満たす角の非可算性が得られます。
[IV.7.3](../ANNSUedaBridge/SchroederPicard.lean) の形式的自明性には無理回転という条件だけで十分です。
この例で解析的に線形化できないことには小周期軌道を使います。

## 障害類と三分類

曲面の直線束について、[`Line.JetSection.lemma_6_8`](../ANNSUedaBridge/ObstructionClass.lean) は
$n$ 次の**指定したフレーム**が一段持ち上がるかを $H^1(C,I^{n+1}/I^{n+2})$ の障害類で判定します。
Hausdorff な複素曲面内のコンパクトな被約解析曲線で一次のユニタリな比較を固定すると、
[IV.8.3](../ANNSUedaBridge/JetLiftReduced.lean) から、上田可逆層の $n$ 次での自明性と
位数 $n+1$ の実現が同値になります。
入力は `h : interior C = ∅` と `ha : A.Order 1` です。懸垂では `A := S.scaled`、
`h := S.thin`、`ha := S.scaled_order` を使えます。
式 (312) での $p_{jk}-1$ の主要項は
$I^{m+1}$ を法として $-f_{jk,m+1}w_j^m$ です。
滑らかなコンパクト曲線で `A.Order (n+1)` があれば、
[`System.type_iff_conormal`](../ANNSUedaBridge/FrameDetection.lean) が
$H^1(C,N^{-(n+1)})$ の類の非消滅から有限型 $n+1$ を判定します。
$q>0$、$\mu^q=1$ の場合、[`S.return_obstruction`](../ANNSUedaBridge/FrameReturn.lean) では
対応する反復と恒等写像の差の消滅次数が $n+2$ になります。

| [IV.8.5 の分類](../ANNSUedaBridge/JetClassesSmooth.lean) | [懸垂 (309) における同値条件](../ANNSUedaBridge/JetClassesSuspension.lean) |
| --- | --- |
| α　有限型 | `S.alpha_iff_root` で、乗数が有限位数かつ芽が非周期的であること。 |
| β　上田可逆層が解析的に自明 | `S.beta_iff_linearizable` で、芽が解析的に線形化できること。 |
| γ　上田可逆層が形式的に自明で解析的には非自明 | `S.gamma_iff_rotation` で、乗数が無理回転かつ芽が解析的に線形化できないこと。 |

[IV.8.7](../ANNSUedaBridge/FrameEvery.lean) でも同じ被約曲線と位数 1 の系を使います。
上田可逆層が形式的に自明なら、
全ての有限段の大域関数と単元が完備化へ持ち上がることを示します。クラス γ でもこの持ち上げは可能です。
[V.3.4](../ANNSUedaBridge/JetClassesMetric.lean) では、滑らかなコンパクト連結曲線に位数 1 の系を与え、
因子束 $[C]$ に曲線の近傍で滑らかな半正値計量を仮定すると、無限型と上田可逆層の形式的自明性が得られます。
高次元の超曲面はこの曲面版の対象外です。

懸垂 (309) について [`S.corollary_3_6`](../ANNSUedaBridge/FlowCorollary.lean) は、
線形化可能性、因子束 $[C]$ の滑らかな半正値性、正則管状近傍の存在、局所擬凸開近傍基の存在の同値を与えます。
ここで計量を考えるのは曲面上の $[C]$ で、これを曲線に制限したものが法束です。
