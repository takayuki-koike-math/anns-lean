# 上田類、ジェットの持ち上げとアフィン直線束

[English](JETS_AND_AFFINE.md) · [定義関数系](#defining-functions) · [横断比較](#comparison-jet-lifting) · [共役ジェットの延長](#obstruction) · [アフィン直線束](#affine) · [ビルドと利用](../README.ja.md#ビルドと利用)

IV.8.1 では曲面内の曲線に沿う定義関数系の持ち上げを上田類で判定し、IV.8.8・11 では比較や共役のジェットを一段延長する条件を扱います。V.4.10 ではアフィン直線束上の多重劣調和関数の増大度と定数性を扱います。まとめて使うには `import ANNS.Ueda` を、個別に使うには以下の各用例の `import` を指定してください。

<a id="defining-functions"></a>

## IV.8.1 · 指定した定義関数系の持ち上げと上田類

[ANNS p. 663](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=681) · [`proposition_8_1_local`](../ANNSUedaBridge/Ueda81ArbitraryLifts.lean#L66)

Hausdorff な複素曲面内の滑らかなコンパクト曲線で、余法束のユニタリ平坦な延長と位数 μ ≥ 1 の定義関数系を指定します。障害類は Hom(I/I², I^(μ+1)/I^(μ+2)) を係数とする H¹ の元で、係数層は余法束の μ 乗と同一視できます。この類は局所的な持ち上げの選択によらず、元の系に制限される位数 μ + 1 の系が存在するとき、かつそのときに限り消えます。

`FlatData.proposition_8_1_local` は、ある被覆上で局所的な持ち上げが存在し、どの被覆でもそこで選んだ局所的な持ち上げの差が同じ類を与えることを示します。μ = n + 1 として `F : D.DefiningMap n` を指定します。`F.ueda_zero_iff hs hc` では、持ち上げた射と自然な商写像との合成が F に等しいことを、層の射の等式で表します。代表コサイクルを [wᵢ] に作用させると I^(μ+2) を法として [Tᵢⱼ wⱼ − wᵢ] を得ます。差は ψⱼ − ψᵢ の順です。逆数を使う式 (312) との符号の対応は `class_sign` を参照してください。

局所枠の像から始める場合は `FlatData.DefiningJet`、定義関数から始める場合は `System` と `SameJet` を使えます。曲面内の曲線の場合を扱い、高余次元の場合は含みません。 既存の `A.Order (n+1)` からは `definingMap` で射を作り、`definingMap_lifts` で同じ座標系の一段の持ち上げに戻せます。

```lean
import ANNSUedaBridge.Ueda81ArbitraryLifts
import ANNSUedaBridge.Ueda81AtlasComparison
import ANNSUedaBridge.Ueda81FirstComparison

#check ANNS.ChapterIV.SmoothCurve.System.FlatData.proposition_8_1_local
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.proposition_8_1
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.ueda_zero_iff
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.ueda
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.equivalence
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.uedaClassHom_zero
#check ANNS.ChapterIV.SmoothCurve.System.homCycle_value
#check ANNS.ChapterIV.SmoothCurve.System.proposition_8_1
#check ANNS.ChapterIV.SmoothCurve.System.class_sign
#check ANNS.ChapterIV.SmoothCurve.System.definingMap_comparison
#check ANNS.ChapterIV.SmoothCurve.System.definingMap_lifts
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.Represents.unique_comparison
```

<a id="comparison-jet-lifting"></a>

## IV.8.8 · 斉次補正による指定した横断比較ジェットの持ち上げ

[ANNS p. 669](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=687) · [`lemma_8_8`](../ANNSUedaBridge/LiftComparison.lean#L73)

一次の比較を固定し、各成分の許容される持ち上げ全体が指定した補正空間の平行移動になるとします。ν ≥ 2 で Ker δν の各元が、射の行列と両立する複素定数係数の ν 次斉次ベクトル多項式 Q で表され、X ↦ X + Q(X) の後合成が許容性を保つと仮定します。すべての正の次数に許容される自然な比較が存在すれば、指定した任意の μ 次の比較を μ + 1 次へ持ち上げられます。

図式 D に対して `D.T μ` は各モデルの有限ジェット上の大域切断の組を使います。許容成分は指定された自己同型の逆写像との合成で与え、制限も射の条件に含めます。許容される持ち上げのアフィン空間を `D.AffineLifts`、射と両立する補正の仮定を `D.Represented` に渡します。`D.lemma_8_8 hM hQ hne μ hμ u` は指定した比較 `u` の持ち上げを返します。証明では高次のジェットに 2 次から μ 次まで順に補正を加えます。 有限次数の持ち上げまでで、解析的収束は含みません。

```lean
import ANNSUedaBridge.LiftComparison

#check ANNS.ChapterIV.ComparisonJet.Diagram.lemma_8_8
#check ANNS.ChapterIV.ComparisonJet.Diagram.T
#check ANNS.ChapterIV.ComparisonJet.Diagram.AffineLifts
#check ANNS.ChapterIV.ComparisonJet.Diagram.Represented
#check ANNS.ChapterIV.ComparisonJet.Diagram.InKernel
#check ANNS.ChapterIV.ComparisonJet.Diagram.restrict
```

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

### コンパクト化と無限遠でのノルムを構成する

`theorem_4_10` と同じ入力で [`theorem_4_10_compactified g hg ht hn`](../ANNSUedaBridge/Koike410PCompactified.lean) が使えます。コンパクト化と、ちょうど無限遠切断上で零になる連続関数 $r$ を構成し、`Conclusions` で $1/r$ を用いた (i)–(iii) を得ます。(ii) では実数値の $u$ に対し、無限遠で一様に $|u|r\to0$ となることを仮定します。

```lean
import ANNSUedaBridge.Koike410PSmoothTheorem

open ANNS.ChapterV.Affine.Projective

#check theorem_4_10_compactified
#check Conclusions
#check compactification
#check regular_infinity
#check transition_chart
#check regular_change
#check norm_param
#check frame_pos
#check frame_continuous
#check theorem_4_10_smooth
#check MetricRadius
#check smooth_factor
#check smooth_square
#check MetricRadius.conclusions
```

[`compactification`](../ANNSUedaBridge/Koike410PDense.lean) はアフィン直線束を `Total D` の稠密な開集合と同定します。射影と無限遠切断は正則です。逆数座標 $v_i=1/w_i$ では無限遠切断が $v_i=0$ で表されます。$U_i\cap U_j$ 上の[座標変換](../ANNSUedaBridge/Koike410PAnalyticOverlap.lean)は、$v_j=0$ も含め、分母が零でない範囲で正則です。

$$
v_i=\frac{v_j}{\rho_{ij}(x)+a_{ij}(x)v_j}.
$$

[`norm_param`](../ANNSUedaBridge/Koike410PLocalNorm.lean) により、$v_i=0$ を含む近傍で $r=|v_i|G_i$ と書けます。[因子 $G_i$](../ANNSUedaBridge/Koike410PNorm.lean) は正の連続関数で、この評価に $G_i$ の滑らかさは必要ありません。

[`theorem_4_10_smooth`](../ANNSUedaBridge/Koike410PSmoothTheorem.lean) では $G_i$ を滑らかな正の関数に取ります。無限遠切断上を含めて $r^2$ は滑らかで、$r$ 自身は連続です。同じコンパクト化上で `MetricRadius D r` を満たす別の $r$ を選んだときも、`MetricRadius.conclusions` からその $r$ に対する (i)–(iii) が得られます。

#### 無限遠切断の上田型

底が曲線なら、無限遠切断は複素曲面内の滑らかな曲線です。逆数座標の芽が各点で定義イデアルを生成します。[`Ruled.definingCover`](../ANNSUedaBridge/Koike410PGenerator.lean) はこれらを上田理論で使う定義関数系にまとめます。

V.4.10 の仮定のもとで、[`Ruled.type_one_intrinsic`](../ANNSUedaBridge/Koike410PFiniteType.lean) はこの曲線が上田の意味で有限型 1 であることを示します。平坦な枠から位数 1 の系を作ります。位数 2 の系があれば元のアフィン束の正則大域切断が得られ、仮定に矛盾します。

[`Ruled.affine_and_ueda`](../ANNSUedaBridge/Koike410PBothTheorems.lean) は、V.4.10 と [V.4.6](UEDA.ja.md) に同じ半径 $r$ を使います。任意の $a>1$ に対し、無限遠切断の穿孔近傍で $r^{-a}$ と同程度に増大する強多重劣調和関数が存在します。一方、$0<d<1$ に対し、実数値多重劣調和関数 $u$ が切断に近づくとき $u r^d\to 0$ を満たせば、穿孔近傍を縮めると $u$ は定数になります。

```lean
import ANNSUedaBridge.Koike410PBothTheorems

open ANNS.ChapterV.Affine.Projective

#check Ruled.smooth
#check Ruled.generates
#check Ruled.definingCover
#check Ruled.first
#check Ruled.section_of_order
#check Ruled.type_one_intrinsic
#check Ruled.affine_and_ueda
```

### 無限遠の因子のノルムで使う

コンパクト Hausdorff 空間への埋め込み $e$ と、無限遠因子の標準切断のノルム $r$ の局所表示 [`InfinityCharts D e r`](../ANNSUedaBridge/Koike410Chart.lean) を指定する場合は、[`theorem_4_10_divisor`](../ANNSUedaBridge/Koike410Divisor.lean) を使います。ある穿孔近傍で正の定数 $a,b$ による評価 $a/r\le\Psi\le b/r$ が得られます。

### 証明の流れ

1. Chern 類の仮定から[ユニタリな枠を選び](../ANNSUedaBridge/AffineUnitary.lean)、[V.4.7 の多重調和な原始コチェイン](FORMAL_SPACES.ja.md#primitives)を使います。この座標で $\Psi=|w_i+h_i|$ は[枠によらず](../ANNSUedaBridge/AffineGauge.lean)、零点でも[支持する多重調和関数](../ANNSUedaBridge/AffineNorm.lean)を使って多重劣調和性が示せます。
2. 定数性の証明では原論文 §4 の葉の議論を、[局所正則グラフ上の接触点の移動](../ANNSUedaBridge/AffineContact.lean)と[コンパクトな帯での最大値原理](../ANNSUedaBridge/AffineBand.lean)で置き換えています。最大値をとる点の中で $\Psi$ が最大の点を選ぶと、内部の接触を排除できます。
3. 底が曲線なら $\sqrt{1+\Psi^2}$ に[重み付きの局所補正](../ANNSUedaBridge/AffineCost.lean)を加え、[有限平均](../ANNSUedaBridge/AffineAverage.lean)で厳密な正値性を得ます。[Stein 性の判定](../ANNSUedaBridge/AffineStein.lean)には第III章の結果を使います。高次元では[一つの正則方程式で一点を孤立させることができない](../ANNSUedaBridge/AffineOneEquation.lean)ことから、[コンパクトなレベル集合上の最大点で矛盾](../ANNSUedaBridge/AffineObstruction.lean)を導きます。
