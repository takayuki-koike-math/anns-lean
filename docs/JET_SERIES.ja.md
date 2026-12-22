# IV.3.4 · どの形式的コホモロジー類が解析的な芽から来るか

[English](JET_SERIES.md) · [Lean の用例 3 件](../Examples/JetSeries.lean) · [IV.6.14 と形式原理](ELLIPTIC_LINE.ja.md) · [上田理論](UEDA.ja.md) · [最良定数](FLAT_BOUNDS.ja.md)

楕円曲線 $Y$ 上のユニタリ平坦な正則直線束 $F\to Y$ をとり、全空間の**零切断 $Z$ 全体に沿う芽**を考えます。[例 IV.3.4（624–625 頁）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=642) の主題は、解析的な $H^1$ の類を Taylor 係数からどこまで復元できるかという問題です。有限次近傍の第 1 コホモロジーの類はどれも解析的に実現できます。任意の形式的な類を一つの解析的な芽で全次数にわたって実現できるかは、$F$ の位数で決まります。

```lean
import ANNSUedaBridge.FormalTrichotomy

open ANNS.ChapterIV.JetTopology.LinearTube

#check LinearModel.example_3_4
#check LinearModel.example_3_4_injective
#check LinearModel.example_3_4_embedding
#check LinearModel.example_3_4_torsion
#check LinearModel.formula_288_range
```

## 比較写像の読み方

[`LinearModel.formalMap P b h l`](../ANNSUedaBridge/DiscCompletion.lean) は次の連続な複素線形写像です。

$$
r\colon H^1_{\mathrm{an}}\longrightarrow H^1(Z,\widehat{\mathcal O}).
$$

始域 `Germ P` は、円板束を縮めて得られる第 1 コホモロジーの局所凸帰納極限です。[`cohomology`](../ANNSUedaBridge/EllipticPrinciple.lean) がこれを解析的な芽の層の第 1 コホモロジーと線形同相で同定します。終域 `(JetSystem.completed (center V)).HOne` には有限次近傍から定まる[射影極限位相](../ANNSUedaBridge/JetLimitTopology.lean)を入れます。`formalMap_jet` は $r(x)$ の $\mu$ 次への射影が `truncate P b h l μ x` に等しいことを表します。

| $F$ の場合分け | 単射 | 全射 | 位相的埋め込み |
|---|---|---|---|
| 有限位数 $m\ge 1$ | はい | いいえ。像は稠密 | いいえ |
| 無限位数、$\alpha(F)>0$ | はい | はい | はい。線形同相 |
| 無限位数、$\alpha(F)=0$ | いいえ | はい | いいえ |

冒頭の [3 つの宣言](../ANNSUedaBridge/FormalTrichotomy.lean)は順に全射性、単射性、位相的埋め込みを判定します。`IsOfFinAddOrder (line P)` は Picard 類が有限位数であることを表します。無限位数のとき、[`alpha P h`](../ANNS/ChapterIII/FiberLineRate.lean) はユニタリ指標 $c$ とユニタリ距離 $d$ から定めた $\liminf_{n\to\infty} d(0,nc)^{1/n}$ です。用例 1 は単射性の判定を系 IV.6.14 と組み合わせ、この場合に $r$ の単射性と直線束の形式原理が同値であることを示します。

## 有限位数と式 (288)

$F$ の位数をちょうど $m$ とします。$F^m$ のユニタリ自明化と $H^1(Y,\mathcal O_Y)$ の基底を選び、それと両立するファイバー座標で $u=w^m$ とおくと、[式 (288)（625 頁）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=643) は次の包含写像になります。

$$
\mathbb C\{u\}\hookrightarrow\mathbb C[[u]],\qquad
\sum a_k u^k\longmapsto (a_k)_{k\ge 0}.
$$

$\mu$ 次近傍では $u^{\lfloor\mu/m\rfloor}$ の係数まで残ります。例えば $m=3$、$\mu=8$ なら、ファイバー次数 $0,3,6$ にあたる $a_0,a_1,a_2$ です。

* [`example_3_4_torsion`](../ANNSUedaBridge/TorsionFormalPrinciple.lean) に `hm : 0 < m` と `ord : addOrderOf (line P) = m` を渡せば、解析側、完備化、全てのジェットに同時に使える座標が得られます。[`PowerGerm.Block m μ`](../ANNSUedaBridge/PeriodicJets.lean) は係数ベクトル `Fin (μ / m + 1) → ℂ` を表します。
* 自分で選んだ座標を使う場合は [`formula_288_commutes`、`formula_288_truncates`、`formula_288_range`](../ANNSUedaBridge/FormalSeriesRange.lean) を参照してください。単射性、像の稠密性、全射にならないこと、位相的埋め込みにならないことを使うだけなら、[`torsion_properties`](../ANNSUedaBridge/TorsionMapProperties.lean) に共通の仮定と有限位数の証明を渡せば十分です。

用例 2 は形式級数 $\sum k!u^k$ を扱います。[`truncate_surjective`](../ANNSUedaBridge/LinearTruncation.lean) により、各有限次数での切り詰めには解析的な持ち上げが存在します。ここで持ち上げは $\mu$ に依存して構いません。[階乗の増大](../ANNSUedaBridge/DivergentFormal.lean)により、全ての次数の係数を一つの収束べき級数で実現することはできません。

位相の違いは列 $N!u^N$ に現れます。この列は[係数ごとに 0 に収束](../ANNSUedaBridge/FactorialSequence.lean)します。一方、芽の位相で[連続な線形汎関数](../ANNSUedaBridge/FactorialContinuity.lean) $\sum a_k u^k\mapsto\sum a_k/k!$ の値はどの項でも $1$ です。この[べき級数の議論](../ANNSUedaBridge/FactorialGerms.lean)だけなら `ANNSUedaBridge.FactorialGerms` を直接 import できます。

## 無限位数と核

[`example_3_4_nontorsion`](../ANNSUedaBridge/ConstantFormalPrinciple.lean) は各有限次近傍と完備化の $H^1$ をいずれも $H^1(Y,\mathcal O_Y)$ と同定します。基底からの引き戻しは $r$ の連続な右逆で、$r$ の核は `Germ P` における零の閉包です。$\alpha(F)>0$ のとき $r$ は線形同相です。$\alpha(F)=0$ のとき、用例 3 は [`formula_245`](../ANNSUedaBridge/CriticalCompletion.lean) から、完備化と全ての有限次近傍で消える**一つの非零の解析的な類**を取り出します。その代表元は $Z$ 全体を含む任意の開近傍で非零の類を与えます。

## 利用時に用意するもの

[用例ファイル](../Examples/JetSeries.lean)に座標と位相の設定があります。[IV.6.14](ELLIPTIC_LINE.ja.md) と同様に、コンパクト、連結、Hausdorff、第二可算な複素曲線 `b : B.Pure 1` 上の直線束の有限被覆による表示 `P`、ユニタリ平坦性 `h`、各パッチの平面への正則埋め込み `l : PlaneCover P`、標準束の類が零であること `k : Elliptic.CanonicalZero b`、同じ被覆が良被覆であること `g : Good P.U` を用意します。冒頭の 3 つの判定には `P b h l k g` の順で渡します。比較写像とその核の公式、有限次への全射性には `P b h l` と該当する型クラスの仮定で足ります。ここで扱う比較写像は、直線束の零切断に沿う第 1 コホモロジーに関するものです。
