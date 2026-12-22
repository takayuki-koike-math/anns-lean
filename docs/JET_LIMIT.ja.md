# IV.2　有限ジェット、逆極限と茎

[English](JET_LIMIT.md) · [正則関数の芽と形式単元](ADIC_GERMS.ja.md) · [上田理論](UEDA.ja.md) · [ANNS 本文608–609頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=626) · [616–617頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=634)

**完備化した層の茎は、局所環を完備化したものと一致するでしょうか。** 中心の孤立点では一致します。一方、$\mathbb C^2$ の直線 $w=0$ に沿って完備化すると、原点での自然な写像は単射ですが全射ではありません。違いは、すべての係数に共通の定義域が取れるかどうかにあります。

```lean
import ANNSUedaBridge.FiniteJetPlaneExample

open ANNS.ChapterIV.JetTopology
open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage

#check jet_complex
#check closed_inclusion
#check induced_truncation
#check completionIso
#check preserves_iff
#check preserves_isolated
#check Cylinder.Plane.remark_2_20
#check Cylinder.Plane.not_preserves_jet_limit
#check Cylinder.Plane.all_finite_not_joint
```

## IV.2.1・IV.2.4・IV.2.21　モデルを固定した場合

複素空間 $X$ と連接な定義イデアル $J$ を固定し、$\mathcal O_X/J$ の台を $C$ とします。第 $n$ 次近傍の構造層は $C$ 上の $\mathcal O_X/J^{n+1}$ です。$m\le n$ のとき、第 $m$ 次近傍から第 $n$ 次近傍への包含は $X$ 上の閉埋め込みで、茎の引き戻しは第 $m$ 次までの切り詰めに一致します。

[`completionIso`](../ANNSUedaBridge/FiniteJetLimit.lean) は、$C$ 上の完備化層をこれらの可換環の層の逆極限と同定します。モデルを変える射に関する関手性や、形式複素空間の一般的な定義までは扱っていません。

$p\in C$ で各有限段の茎を取ってから逆極限を取ると、$\mathcal O_{X,p}$ の $J_p$ 進完備化が得られます。[`preserves_iff`](../ANNSUedaBridge/FiniteJetStalkPreservation.lean) によると、茎を取る操作がこの逆極限を保つための必要十分条件は、完備化層の茎からこの局所環の完備化への自然な写像が全単射となることです。[有限ジェットの用例](../Examples/FiniteJetLimit.lean)で型を確認できます。

## IV.2.20　二次元複素空間内の直線

座標を $(z,w)$、$J=(w)$ とし、[正則関数の層から両方の環を計算](../Examples/PlaneCompletion.lean)します。$z$ 軸の開集合 $A$ 上で完備化層の切断は $\mathcal O(A)[[w]]$、原点の局所環の完備化は $\mathcal O_{\mathbb C,0}[[w]]$ です。自然な写像は係数ごとに芽を取る操作に当たります。

具体的に、次の形式級数を考えます。

$$
\sum_{k\ge 1}\frac{w^k}{1-kz}.
$$

有限次まで切り詰めると、どの次数でも二変数の正則関数の芽に持ち上がります。ところが、極 $1/k$ が原点に近づくため、全係数に共通の原点の近傍は取れません。[`all_finite_not_joint`](../ANNSUedaBridge/FiniteJetPlaneExample.lean) は、各有限段の芽が両立しても、完備化層の茎の一つの元で全段を同時に実現できないことを示します。

[この茎をさらに完備化](../ANNSUedaBridge/AdicPlaneCompletion.lean)すると局所環の完備化と一致します。ここでは $w$ に関する収束を要求していません。形式単元を正則関数の芽で実現できるかという別の問題には、[IV.2.22・IV.6.4 の階乗級数](ADIC_GERMS.ja.md)が使えます。
