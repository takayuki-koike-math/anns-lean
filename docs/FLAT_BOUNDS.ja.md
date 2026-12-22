# IV.3.5–6、IV.3.8–9 · コンパクト Riemann 面上の原始元の評価

[English](FLAT_BOUNDS.md) · [Lean の用例 4 件](../Examples/FlatBounds.lean) · [ジェットと形式級数](JET_SERIES.ja.md) · [楕円曲線の場合](ELLIPTIC_LINE.ja.md) · [上田理論](UEDA.ja.md)

コンパクト連結 Riemann 面 $Y$ 上のユニタリ平坦な正則直線束 $F\to Y$ をとり、その全空間の**零切断 $Z$ 全体に沿う芽**を考えます。各正次数で線形の Čech 方程式を解くための最良定数が高々指数的に増大するかを調べると、直線束の形式原理（FPLB）が成り立つか判定できます。

```lean
import ANNSUedaBridge.MetricCriterion
import ANNSUedaBridge.BanachPrimitive

open ANNS.ChapterIV.JetTopology
open ANNS.ChapterIV.JetTopology.LinearTube.LinearModel

#check Best.Flat.lemma_3_5
#check theorem_3_6
#check formal_principle_iff_growth
#check surface_formal_principle
#check remark_3_8_disc
#check theorem_3_6_weighted
```

幾何の結果は `MetricCriterion` から全て利用できます。閉値域をもつ作用素の評価には `BanachPrimitive` を使います。FPLB の算術的な判定だけなら `ANNSUedaBridge.SurfacePrinciple` で足ります。

## 講義ノートとの対応

* [IV.3.5–6 と式 (289)（625–627 頁）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=643) の原文はコンパクトな被約複素空間上のベクトル束を扱います。ここでの幾何学的な形式化は**滑らかなコンパクト曲線上のユニタリ平坦直線束の場合**です。原文の記号で $E=F^\vee$ とおくので、$n$ 次の係数は $F^{-n}$ に値をとります。
* [IV.3.8–9（628 頁）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=646) は小分母との関係と計量を替えたときの比較です。[系 IV.6.14（656 頁）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=674) の原文は楕円曲線に対する FPLB の判定です。[`surface_formal_principle`](../ANNSUedaBridge/SurfacePrinciple.lean) では、次の表示を与えた任意の種数のコンパクト連結 Riemann 面にこの判定を拡張しています。

### 幾何の判定に必要な入力

[用例ファイル](../Examples/FlatBounds.lean)に型クラスの設定があります。コンパクト、連結、Hausdorff、第二可算な複素曲線 `b : B.Pure 1` 上の正則直線束の表示 `P`、ユニタリ平坦性 `h : P.IsUnitaryFlat`、次の 2 条件を満たす有限被覆 `P.U` を用意します。

* `l : PlaneCover P` は各パッチの平面への正則埋め込みを与えます。
* `g : Good P.U` は有限個のパッチの交わりが空でなければ可縮であることを表します。

`surface_formal_principle P b h l g` は標準束の自明化を要求しません。式 (289) の定数を使うときは、与えた局所枠の遷移関数系を指定する `p : Represents P a` も渡します。[`ANNS.ChapterIII.FiberExpansion.Line.represents h`](../ANNS/ChapterIII/FiberLineClass.lean) からこの組 `⟨a,p⟩` が得られます。

## 式 (289) の最良定数

ユニタリ座標での遷移関数を $t_{ij}$ と書きます。有界で、通常の正則複体で完全な右辺 $q$ に対して、次の方程式を解きます。

$$
t_{ij}^{-n} f_j-f_i=q_{ij}.
$$

[`Best.Flat.problem B a n`](../ANNSUedaBridge/FlatPrimitive.lean) は、通常の[正則な解の存在](../ANNS/ChapterIII/FiberOverlapEquation.lean)と、下限をとる際の原始元の有界性を区別します。`Best.Flat.C B a n` の[定義](../ANNSUedaBridge/PrimitiveCost.lean)は次の通りです。

$$
C_n=\max(1,\kappa_n),\qquad
\kappa_n=\sup_{q\ne 0}\frac{\inf_{\delta f=q}\|f\|_\infty}{\|q\|_\infty}.
$$

非零の完全な右辺がなければ上限は 0 とします。[`Best.Flat.all_finite` と `Best.Flat.lemma_3_5`](../ANNSUedaBridge/FlatPeriodic.lean) は各 $n\ge 0$ で評価定数が有限であり、ノルムが $2C_n\|q\|_\infty$ 以下の有界な正則解が存在することを示します。[下限の性質](../ANNSUedaBridge/PrimitiveSharp.lean)から $2C_n$ は $C_n$ より真に大きい任意の定数に替えられます。下限の達成も解の線形な選択も仮定しません。用例 1 はこの議論を閉値域をもつ連続線形写像に適用する [Banach 空間版](../ANNSUedaBridge/BanachPrimitive.lean)です。

## 評価から幾何へ

[`theorem_3_6 P b h l g p`](../ANNSUedaBridge/FlatCriterion.lean) は次の 3 条件の同値を示します。`.1` で 1 と 2、`.2` で 2 と 3 の同値を取り出せます。

1. $Z$ に沿う解析的な芽の層の $H^1$ が自然な位相で Hausdorff である。
2. この $H^1$ から完備化した構造層の $H^1$ への制限写像 [`JetSystem.rhoHat (center V)`](../ANNSUedaBridge/CompletedRestriction.lean) が単射である。
3. `Best.Exponential (Best.Flat.C B a)` が成り立つ。すなわち、ある $A,B_0>0$ があり、全ての $n\ge1$ で $C_n\le A B_0^n$ となる。

`formal_principle_iff_growth` は条件 3 と [FPLB](../ANNSUedaBridge/FormalLineClass.lean) の同値を与えます。FPLB とは、$Z$ に沿って形式的に自明な直線束が、近傍を縮めれば正則に自明となることです。用例 2 は [`Best.growth_iff`](../ANNSUedaBridge/PrimitiveGrowth.lean) によってこれを実際の解の評価に言い換えます。最良定数が条件 3 を満たしていても、粗い上界をとると指数的増大を超える場合があります。

| $F$ の Picard 類 | 結論 |
|---|---|
| 有限位数 | 共鳴次数を含む全ての次数に[共通の定数](../ANNSUedaBridge/FlatPeriodic.lean)で評価できる。FPLB は成立。 |
| 無限位数、$\alpha(F)>0$ | 最良定数の増大は高々指数的。FPLB は成立。 |
| 無限位数、$\alpha(F)=0$ | 各次数の定数は有限だが指数評価は不成立。[式 (245) の類](../ANNSUedaBridge/CriticalCompletion.lean)は非零で形式的には零。FPLB は不成立。 |

無限位数でユニタリ指標を $c$、$d_n=d(0,nc)$ とおくと、[`alpha P h`](../ANNS/ChapterIII/FiberLineRate.lean) は $\liminf d_n^{1/n}$ です。[`constants_controlled`](../ANNSUedaBridge/FlatCriterion.lean) は正次数で $C_n$ の上界 $\max(1,K/d_n)$ を、[`Best.Flat.lower_distance`](../ANNSUedaBridge/FlatConverse.lean) は下界 $1/(K'd_n)$ を与えます。定数 $K,K'$ は $n$ に依存しません。

## 計量の変更と円板束の縮小

**IV.3.9**　$E$ 上の長さの比を $w$ とします。[`Best.Flat.Comparable w R`](../ANNSUedaBridge/MetricWeights.lean) は $R\ge1$ と $R^{-1}\le w(x)\le R$ を要求します。$n$ 次では原始元と右辺の両方に[点ごとの重み](../ANNSUedaBridge/WeightedSup.lean) $w(x)^n$ を掛けて測ります。[最良定数の比](../ANNSUedaBridge/MetricCriterion.lean)はどちら向きにも $(R^2)^n$ 以下です。長さの二乗で計量を比較する原文の記号では $D=R^2$ として $D^n$ 以下です。$Y$ 上で正かつ連続な $w$ はこの条件を満たします。用例 3 は有界な実関数 $f$ を用いて $w=e^f$ とした場合です。不連続な重みに対しても点ごとの上限を使い、開近傍を定める位相はそのままです。

**IV.3.8**　無限位数で $\alpha(F)>0$ とします。[`remark_3_8_disc`](../ANNSUedaBridge/AllModes.lean) は半径 $r$ の円板束 `stageDisc i` 上の類を扱います。指定した小さい回転不変領域が [`Overlap.Inside`](../ANNS/ChapterIII/FiberLaurentTails.lean) を満たすとき、その領域への制限で類が消えることと完備化で消えることが同値です。例えば半径 $0<s<\alpha(F)r$ の円板を使えます。用例 4 ではこの条件を全ての有限次ジェットの消滅に言い換えます。

これらは第 1 コホモロジーの比較写像の単射性に関する判定です。ここから全ての形式的な類の収束、$H^1$ の有限次元性、非線形な座標変換の収束までは従いません。楕円曲線上の有限位数の場合に全射性が破れる具体例は[式 (288)](JET_SERIES.ja.md) にあります。
