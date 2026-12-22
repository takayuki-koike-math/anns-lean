# 共役ジェットとアフィン直線束

[English](JETS_AND_AFFINE.md) · [共役ジェットの延長](#obstruction) · [アフィン直線束](#affine) · [ビルドと利用](../README.ja.md#ビルドと利用)

IV.8.11 では指定した共役ジェットを次の次数へ延長できるかを判定します。V.4.10 ではアフィン直線束上の多重劣調和関数の増大度と定数性を扱います。両方とも `import ANNS.Ueda` で使えます。個別に使うには以下の `import` を参照してください。

<a id="obstruction"></a>

## IV.8.11　共役ジェットを一段延長するための障害類

[ANNS 本文677–678頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=695) · [七つの用例](../Examples/SchroederJets.lean)

```lean
import ANNSUedaBridge.SchroederLiftingCriterion

open ANNS.ChapterIV.Conjugacy

#check proposition_8_11
#check proposition_8_11_germ
#check Fixed.comparison_class
#check Fixed.differences_of_lifts
#check Fixed.unique_formal
#check Fixed.formal_with_inverse
```

原点を固定する正則な芽 $f$ の乗数を $\lambda\ne0$ とします。$n\ge2$ とし、一次係数が 1 で、第 $n-1$ 次まで共役を与えるジェットを固定します。$n$ は講義ノートの $\mu$ です。Lean の `Jet n` は第 $0$ 次から第 $n-1$ 次までの係数を記録します。

ジェットとその多項式表示から始めるには [`proposition_8_11`](../ANNSUedaBridge/SchroederProposition.lean) を使います。正則な代表 $h$ について $h(0)=0$、$h'(0)=1$ と式 (318)

$$
f(h(w))-h(\lambda w)=r w^n+O(w^{n+1})
$$

を与えるには [`proposition_8_11_germ`](../ANNSUedaBridge/SchroederLiftingCriterion.lean) を使います。$h$ を $h+bw^n$ に替えると、$r$ は $r-(\lambda^n-\lambda)b$ に変わります。したがって共役を一段延長する条件は式 (319) の $(\lambda^n-\lambda)b=r$ です。式 (320) の障害空間における障害類は

$$
[r/\lambda]\in\mathbb C/\operatorname{im}\delta_n,\qquad
\delta_n(b)=(\lambda^{n-1}-1)b
$$

です。この類は **固定した第 $n-1$ 次ジェット** だけで決まり、消滅することと延長できることが同値です。一つの補正を固定すると、それとの差全体が $\ker\delta_n$ に一致します。[`Fixed.comparison_class`](../ANNSUedaBridge/SchroederJetDiscrepancy.lean) は講義ノートの逆の芽を使った比較でも同じ類が得られることを示します。

第 2 次では $h(w)=w$ として $w+bw^2$ を試します。[用例](../Examples/SchroederJets.lean)では $w^3$ を法として次の三通りを確かめられます。

| 芽 $f(w)$ | 補正の条件 |
| --- | --- |
| $2w+w^2$ | $b=1/2$ に限る |
| $w+w^2$ | どの $b$ でも延長できない |
| $w$ | どの $b$ でもよい |

$\lambda^{n-1}\ne1$ なら補正は一意です。[共鳴する場合](../ANNSUedaBridge/SchroederJetCases.lean)、$r=0$ なら係数は自由で、$r\ne0$ なら延長できません。$\lambda$ が 1 の冪根でないとき、[`Fixed.unique_formal` と `Fixed.formal_with_inverse`](../ANNSUedaBridge/SchroederJetCompatible.lean) から、与えたジェットに一致する一意な形式共役とその両側形式逆が得られます。**この級数の収束には別の議論が必要です。**

<a id="affine"></a>

## V.4.10　アフィン直線束に関する小池・上田の定理

[ANNS 本文737–739頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=755) · [束座標での用例](../Examples/Koike410Applications.lean) · [因子のノルムでの用例](../Examples/Koike410Scale.lean)

原論文は T. Koike, T. Ueda, [*Plurisubharmonic Functions on Affine Line Bundles over Compact Kähler Manifolds*](https://ems.press/journals/prims/articles/14298791), Publ. RIMS **61** (2025), 139–152 です。講義ノートの V.4.10 は同論文の定理 1.1–1.3 に対応します。

複素次元 $n$ のコンパクト連結 Kähler 多様体 $M$ 上の正則アフィン直線束 $A\to M$ をとります。遷移写像の線形部で定まる直線束を $L$ とし、整係数第一 Chern 類 $c_1(L)$ が捩れであることと、$A$ に正則切断がないことを仮定します。後者は平行移動類が零でないことと同値です。

```lean
import ANNSUedaBridge.Koike410Divisor

open ANNS.ChapterV.Affine

#check Presentation
#check theorem_4_10
#check InfinityCharts
#check theorem_4_10_divisor
```

### 束座標で使う

[`D : Presentation B J L`](../ANNSUedaBridge/AffinePresentation.lean) に射影、局所正則座標 $w_i$ と逆写像、$L$ の枠、遷移式 $w_i=\rho_{ij}w_j+a_{ij}$ を与えます。枠は任意の正則な枠で構いません。この形では `import ANNSUedaBridge.AffineTheorem` だけで使えます。

`g` と `hg` を Kähler 計量とその条件、`ht : LinearPart.Torsion L`、`hn : ¬ D.HasSection` とします。`h := theorem_4_10 g hg ht hn` と置くと、[各結論](../ANNSUedaBridge/AffineTheorem.lean)を次のように取り出せます。

| ANNS | 原論文 | Lean | 結論 |
| --- | --- | --- | --- |
| (i) | 1.1 | `h.exhaustion` | 連続な多重劣調和な尽きる関数が存在する。無限遠の近くで滑らかで、増大度はファイバー座標の絶対値と同程度。 |
| (ii) | 1.3 | `h.rigid` | 無限遠で $u=o(\lvert w_i\rvert)$ を満たす多重劣調和関数は、穿孔近傍を縮めると定数になる。 |
| (iii) $n=1$ | 1.2(1) | `h.curve h₁` | 全域で滑らかな強多重劣調和な尽きる関数が同じ増大度で存在し、$A$ は Stein である。 |
| (iii) $n\ge2$ | 1.2(2) | `h.high h₂` | $A$ の全域で定義された実数値強多重劣調和関数は存在しない。 |

`h₁ : n = 1` と `h₂ : 2 ≤ n` は底の次元についての仮定です。[`FirstOrder`](../ANNSUedaBridge/AffineOrder.lean) は底の開被覆の各有限縮小に共通の上下界を与えます。[`BelowFirst`](../ANNSUedaBridge/AffineCompare.lean) は底の各点の近くで、任意の $\varepsilon>0$ に対し十分大きい $|w_i|$ で $u\le\varepsilon|w_i|$ となることを求めます。(ii) ではコンパクト Hausdorff 空間への $A$ の埋め込みと、像の補集合の開近傍を指定します。$u$ の値として $-\infty$ も許します。

### 無限遠の因子のノルムで使う

ファイバーごとに射影直線でコンパクト化し、無限遠切断を $Z$、その因子の標準切断のノルムを $r$ とします。[`theorem_4_10_divisor`](../ANNSUedaBridge/Koike410Divisor.lean) にはコンパクト Hausdorff 空間への埋め込み $e$ と局所表示 [`InfinityCharts D e r`](../ANNSUedaBridge/Koike410Chart.lean) を与えます。座標 $v=1/w_i$ を使い、$H(x,v)$ は $v\ne0$ では束座標を通じて $e$ で埋め込んだ点、$v=0$ では無限遠の点を表します。局所的に $r(H(x,v))=|v|G(x,v)$ と書け、$H$ と $G$ は $(x,0)$ で連続、$G(x,0)>0$ とします。

コンパクト化と計量についてはこの局所表示を入力します。ある一つの穿孔近傍で正の定数 $a,b$ による評価 $a/r\le\Psi\le b/r$ が成り立つことは証明の中で導きます。(ii) では実数値の $u$ に対し、無限遠で一様に $|u|r\to0$ となることを仮定します。

### 証明の流れ

1. Chern 類の仮定から[ユニタリな枠を選び](../ANNSUedaBridge/AffineUnitary.lean)、[V.4.7 の多重調和な原始コチェイン](FORMAL_SPACES.ja.md#primitives)を使います。この座標で $\Psi=|w_i+h_i|$ は[枠によらず](../ANNSUedaBridge/AffineGauge.lean)、零点でも[支持する多重調和関数](../ANNSUedaBridge/AffineNorm.lean)を使って多重劣調和性が示せます。
2. 定数性の証明では原論文 §4 の葉の議論を、[局所正則グラフ上の接触点の移動](../ANNSUedaBridge/AffineContact.lean)と[コンパクトな帯での最大値原理](../ANNSUedaBridge/AffineBand.lean)で置き換えています。最大値をとる点の中で $\Psi$ が最大の点を選ぶと、内部の接触を排除できます。
3. 底が曲線なら $\sqrt{1+\Psi^2}$ に[重み付きの局所補正](../ANNSUedaBridge/AffineCost.lean)を加え、[有限平均](../ANNSUedaBridge/AffineAverage.lean)で厳密な正値性を得ます。[Stein 性の判定](../ANNSUedaBridge/AffineStein.lean)には第III章の結果を使います。高次元では[一つの正則方程式で一点を孤立させることができない](../ANNSUedaBridge/AffineOneEquation.lean)ことから、[コンパクトなレベル集合上の最大点で矛盾](../ANNSUedaBridge/AffineObstruction.lean)を導きます。
