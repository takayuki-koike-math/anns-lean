# Question III.2.92　被約平面三重点での反例

ANNS v1.2 p.451 の問いに対する答えは**一般には否定**。被約化の滑らかな点では肯定できる。

`import ANNS.ChapterIII.TriplePointCounterexample` の後で
`open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials` とすると、
`question_2_92` が原文の全称命題の否定、`Triple.counterexample` が強めた存在命題を与える。
[最小例](../Examples/TriplePointCounterexample.lean) と [依存検査](../Verification/TriplePointCounterexampleAudit.lean) も参照。

## 反例

$P(x,y)=xy(x-y)$ とし、$X=\{P=0\}\subset\mathbb C^2$ に被約構造を入れる。
座標軸では $u=0$、対角線では $u=\operatorname{Re}x$ とする。
原点で値は一致する。$u$ と $-u$ のそれぞれには、周囲の $\mathbb C^2$ 全体に連続な多重劣調和延長がある。
一方で、$u$ は原点付近でどの局所埋め込みを使っても $C^1$ 延長を持たない。

### 1　延長の障害

標準の埋め込みで $u$ を延長した実関数 $f$ が原点で実微分可能なら、
$df_0(1,0)=df_0(0,1)=0$ と $df_0(1,1)=1$ が同時に成立し、加法性に反する。
別の局所埋め込みの各座標は $X$ の正則関数の芽だから、標準の埋め込みの周囲に局所的に正則に持ち上がる。
その持ち上げと延長を合成すれば同じ矛盾が生じる。
Lean では `Triple.any_embedding` がこの議論を原点での実微分可能性だけで行う。
`closed_ph` は被約化の局所閉埋め込みによる原文の条件を扱う。

### 2　直線の外で狭義な障壁

$z=(x,y)$、$Q(z)=P(z)z$ と置き、次の連続非負関数を使う。

$$
H(z)=|P(z)x|^{1/4}+|P(z)y|^{1/4}.
$$

$H$ は $X$ 上で消え、$H(\lambda z)=|\lambda|H(z)$。
$P(z)\ne0$ なら $Q$ の両成分は非零である。$P(Q(z))=P(z)^4$ だから、
適切な局所四乗根を選んで $w\mapsto w/\sqrt[4]{P(w)}$ とすれば $Q$ の正則な局所左逆を得る。
各成分の局所八乗根を取った正則写像 $G=(\sqrt[8]{Q_1},\sqrt[8]{Q_2})$ も微分が単射であり、
$H=|G_1|^2+|G_2|^2$ は III.2.85 によりこの点で狭義多重劣調和となる。
$X$ の各点では $H$ の値が最小なので、どの複素直線上でも中心での局所平均不等式が成り立つ。
よって $H$ は全体で多重劣調和である。

### 3　両符号の摂動

$\chi\colon\mathbb R\to[0,1]$ は $s\le1/4$ で 1、$s\ge1/2$ で 0 となる滑らかな関数とする。
Lean では mathlib の `Real.smoothTransition (2 - 4 * s)` を用いた。$z\ne0$ で

$$
g(z)=\chi\!\left(\frac{|x-y|^2}{|x|^2+|y|^2}\right)\operatorname{Re}x,
\qquad g(0)=0
$$

とすると $g|_X=u$ であり、$|g(z)|\le |x|$ から原点でも連続。
非零の各点の近くで、十分小さいすべての実数 $t$ について $H+tg$ が多重劣調和となる。
実際、$X$ の外では III.2.85 の $C^2$ 摂動を用いる。
$X$ 上で原点を除けば $g$ は局所的に 0 または $\operatorname{Re}x$ になる。

単位球面のコンパクト性と正の実数倍に関する一次斉次性から、
すべての非零点に共通の $\delta>0$ が取れる。
原点を通る各直線 $z=\lambda v$ 上では $\chi$ の因子は $\lambda\ne0$ によらず一定であり、
$g(\lambda v)$ は $\lambda$ の実線形関数となる。
従ってこの直線上で $tg$ は調和で、$H+tg$ に原点で下から接する。
これで $|t|<\delta$ に対し原点でも平均不等式が従う。

$0<s<\delta$ とすれば $H/s+g$ と $H/s-g$ が求める二つの多重劣調和延長である。
`Plurisubharmonic.TriplePoint.ambient_signs` と `Triple.psh_both` は III.2.88 の特異点における円板判定を仮定しない。

## 肯定できる場合

被約化の滑らかな点では、双方を同じ局所座標に引き戻して III.2.84 を適用すればよい。
`smooth_reduction_point` はもとの空間が非被約の場合も含む。
一般の点でも `Plurisubharmonic.Space.ph_in_any` により、どの局所埋め込みを固定しても
多重調和延長の存在は、一つの実関数の延長でその両符号が多重劣調和となることと同値である。
