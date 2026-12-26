# 形式複素空間と多重調和な原始コチェイン

[English](FORMAL_SPACES.md) · [モデル](#models) · [点付きの芽](#pointed-germs) · [被約中心の随伴](#center-adjunction) · [コンパクトな中心](#cofinal-leray) · [余法層](#graded-pieces) · [余法層の冪](#hypersurface-powers) · [形式複素空間](#formal-spaces) · [Stein コンパクト](#stein-compacta) · [閉形式部分空間](#closed-formal) · [完備化](#completion) · [ジェット](#jets) · [有限ジェットの位相](#finite-topology) · [形式コホモロジー](#formal-cohomology) · [形式完備化への制限の核](#formal-kernel) · [核の安定化](#kernel-stabilization) · [近傍の芽の Picard 群](#picard-completion) · [多重調和な原始コチェイン](#primitives) · [ビルドと利用](../README.ja.md#ビルドと利用)

複素空間は、非被約であっても形式複素空間です。Lean では `IsComplexSpace R` の証明を `Intrinsic.example_2_9` に渡すと、この結果が使えます。連接イデアルを指定し、その零点集合に沿って完備化する場合は [IV.2.18](#completion) と [IV.2.19](#coherent-completion)をご覧ください。

<a id="models"></a>

## IV.1.1–7・9–11　解析的近傍モデル

[モデル](../ANNSUedaBridge/NeighborhoodModelDefinition.lean)は被約複素空間 $X$ と連接イデアル $J$ の組です。被約中心は $\sqrt{J}$ で定まります。中心のコンパクト性も $J$ 自身が根基イデアルであることも仮定しません。

射は中心の開近傍で定義され、相手側のイデアルを引き戻すと $J$ に含まれる正則写像で表します。二つの代表は共通の開近傍で一致すれば同じ射です。[IV.1.4](../ANNSUedaBridge/NeighborhoodModelCenter.lean) は被約中心に誘導される射を与えます。[IV.1.7](../ANNSUedaBridge/AnalyticNeighborhoodCriterion.lean) によると、指定した射が同型であるための必要十分条件は、その射を表す双正則写像が両イデアルを一致させることです。

モデルの同型類が[解析的近傍空間](../ANNSUedaBridge/AnalyticNeighborhoodProposition.lean)です。モデルを替えても、被約中心の同型類は変わりません。

```lean
import ANNSUedaBridge.NeighborhoodModelProposition
import ANNSUedaBridge.AnalyticNeighborhoodProposition

open ANNS.ChapterIV

#check ANM
#check ANM.center
#check ANM.definition_1_3
#check ANM.lemma_1_4
#check ANM.compose
#check ANM.proposition_1_6
#check ANM.lemma_1_7
#check AnalyticNeighborhoodSpace
#check ANM.proposition_1_10
#check AnalyticNeighborhoodSpace.center
```

<a id="cofinal-leray"></a>

## IV.1.22 · コンパクトな中心に沿う連接層のコホモロジー

[ANNS p. 595](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=613) · [`proposition_1_22`](../ANNSUedaBridge/LerayNeighborhood.lean#L39)

被約中心 Z がコンパクトなモデル上で連接層 F を表します。Z の近傍の任意の有限開被覆に対し、必要なら近傍を縮めて有限 Leray 細分をとれます。包含写像を j とすると、すべての q ≥ 0 で、制限写像は近傍上のコホモロジー群の帰納極限と H^q(Z, j⁻¹F) との同型を与えます。

`proposition_1_22 A hF` の第1成分は II.3.111 の条件です。`stein_refinement` が与える Stein 開集合の和集合が細分後の近傍です。第2成分を q に適用すると、`Along.comparison` がアーベル群の同型であることが得られます。同型そのものは `JetCohomology.germIso`、近傍上で表した類に対する作用は `germIso_apply` で取り出せます。

```lean
import ANNSUedaBridge.LerayNeighborhood

#check ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology.proposition_1_22
#check ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology.cofinal_leray
#check ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology.stein_refinement
```

<a id="graded-pieces"></a>
## IV.2.5 · 余法層と指定イデアルの冪

[講義ノート 609 頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=627) の $S^n$ は $I^n/I^{n+1}$ を表します。ここでは余法層の対称冪との同一視を仮定しません。

近傍モデル `A` とその指定イデアル $I$ を固定します。第0ジェット $i\colon X_0\hookrightarrow X$ は非被約でも構いません。`degree A n` は $I^n$ を $X_0$ に加群として引き戻した連接層です。[短完全列](../ANNSUedaBridge/IdealGradeExact.lean)
$$0\longrightarrow I^{n+1}\longrightarrow I^n\longrightarrow i_*(\mathrm{degree}\ A\ n)\longrightarrow 0$$
により、直像は $I^n/I^{n+1}$ と同型です。第0次数は $\mathcal O_{X_0}$、第1次数は余法層 `normalDual A` です。

[`centerIso`](../ANNSUedaBridge/IdealGradeNotation.lean) は、同じ台をもつ被約中心に沿った逆像と各次数を加法層として比較します。加群の係数には第0ジェットの構造層を使います。[`notation_2_5_invariance`](../ANNSUedaBridge/GradeChangeInvariance.lean) は、中心を含む開近傍に縮小するときも、与えられた同型でモデルを取り替えるときも、第0ジェットの対応する同型に沿って各次数の加群層が同型になることを示します。

```lean
import ANNSUedaBridge.GradeChangeInvariance

open ANNS.ChapterIV.SteinLimit.IdealGrade

#check notation_2_5
#check normalDual
#check degree
#check short
#check zeroIso
#check centerIso
#check pushIso
#check notation_2_5_invariance
#check specified
#check conormalIso
#check restrictDegree
#check restrictConormal
```

<a id="hypersurface-powers"></a>

## IV.2.6 · 滑らかな超曲面の余法層とそのテンソル冪

[ANNS p. 609](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=627) · [`example_2_6_hypersurface`](../ANNSUedaBridge/IdealGradeHypersurface.lean#L91)

純次元 d + 1 の Hausdorff・第二可算な複素多様体に入る純次元 d の滑らかな閉超曲面では、各次数 Iⁿ/Iⁿ⁺¹ は可逆層で、余法層の n 乗と同型です。曲面内の滑らかな曲線では、法線束の双対の n 乗の正則切断層との同型も得られます。

`example_2_6_hypersurface` は IV.2.5 の第0ジェット上で述べ、`submanifold_tensor` は Z のアトラス上で比較します。曲線の場合の `curve_conormal_iso` には III.2.145 の接空間の商で定まる法束の双対を使います。証明は Picard 類を比較して加群層の同型の存在を示します。微分や乗法で定めた特定の写像との一致、高い余次元や一般の対称冪は扱いません。

```lean
import ANNSUedaBridge.IdealGradeCurve

#check ANNS.ChapterIV.SteinLimit.IdealGrade.example_2_6_hypersurface
#check ANNS.ChapterIV.SteinLimit.IdealGrade.submanifold_tensor
#check ANNS.ChapterIV.SteinLimit.IdealGrade.example_2_6_curve
#check ANNS.ChapterIV.SteinLimit.IdealGrade.curve_conormal_iso
#check ANNS.ChapterIV.SteinLimit.IdealGrade.hypersurface_pieces
#check ANNS.ChapterIV.SteinLimit.IdealGrade.degreeTensor
#check ANNS.ChapterIV.SteinLimit.IdealGrade.degreeInvertible
```

<a id="pointed-germs"></a>

## IV.1.13　点付き解析的集合の芽と正則写像の芽

[講義ノート590頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=608) · [Lean](../ANNSUedaBridge/PointedModelBijection.lean#L50)

被約複素空間 $A$ の一点 $x$ のイデアルで定まるモデルを `A.atPoint x` と書きます。解析的集合から始めるときは、`subsetModel` がその標準被約構造を使います。

このモデルから $B$ の点 $y$ での同様のモデルへの射は、$x$ を $y$ に送る正則写像の芽に対応します。`example_1_13` はこの全単射を与え、`example_1_13_comp` は射の合成と芽の合成が対応することを示します。

$x$ の開近傍に縮めてもモデルの同型類は変わりません。`example_1_13_iso` により、二つのモデルが同型であることは、指定した点を対応させる双正則写像が適当な開近傍の間に存在することと同値です。

```lean
import ANNSUedaBridge.PointedModelProposition

open ANNS.ChapterIV.RedCpxSp

#check example_1_13
#check example_1_13_iso
#check example_1_13_shrink
#check example_1_13_comp
#check subsetModel
#check MapGerm
```

<a id="center-adjunction"></a>

## IV.1.14　被約中心をとる関手の充満忠実な左随伴

[講義ノート590–591頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=608) · [Lean](../ANNSUedaBridge/CenterAdjunctionProposition.lean#L33)

被約複素空間 $A$ に零イデアルを付けると、中心は $A$ 全体になります。モデル $M=(X,I)$ の被約中心を $Z(M)$ とすると、次の自然な全単射があります。

$$
\mathrm{Hom}_{\mathrm{ANM}}((A,0),M)\ \simeq\ \mathrm{Hom}_{\mathrm{RedCpxSp}}(A,Z(M)).
$$

実際、射を表す正則写像 $A\to X$ は $I$ を零に引き戻します。$A$ が被約なので $\sqrt{I}$ の引き戻しも零となり、写像は被約中心を一意に経由します。

`centerEquiv` でこの対応を両方向に使えます。`centerAdjunction` は $E(A)=(A,0)$ と $Z$ の随伴 $E\dashv Z$ を与え、`fullyFaithfulE` は $E$ の充満忠実性を示します。

```lean
import ANNSUedaBridge.CenterAdjunctionProposition

open ANNS.ChapterIV.ANM

#check proposition_1_14
#check centerAdjunction
#check centerEquiv
#check fullyFaithfulE
#check E
#check Z
#check adjunction_equiv
```

<a id="formal-spaces"></a>

## IV.2.7–11　形式複素空間

[ANNS 本文610–611頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=628) · [Lean の用例](../Examples/FormalSpaces.lean)

```lean
import ANNSUedaBridge.FormalSpaceCofinal

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change

#check Intrinsic.IsFormal
#check Intrinsic.sheaf_criterion
#check Intrinsic.stage
#check Intrinsic.example_2_9
#check Intrinsic.definition_2_11
#check Intrinsic.fullyFaithful
```

**IV.2.7**　複素局所環付き空間 $X$ で、定義域のどの点でも剰余体での値が零となる切断のイデアルを $\mathfrak n_X$ とします。[定義](../ANNSUedaBridge/FormalSpaceDefinition.lean)と[層による判定](../ANNSUedaBridge/FormalSpaceLimit.lean)から、$X$ が形式複素空間であることは次の二条件と同値です。

1. 構造層を $\mathcal O_X/\mathfrak n_X^{m+1}$ とする各次数の内在的厚化（肥厚）$X^{(m)}$ が複素空間である。
2. 自然な写像 $\mathcal O_X \to \varprojlim_m \mathcal O_X/\mathfrak n_X^{m+1}$ が層の同型である。

**IV.2.8**　`Intrinsic.stage R m` が第 $m$ 次の厚化です。第 0 次の厚化は被約です。各段の加群と Stein 性については [IV.2.16](#formal-modules) をご覧ください。

**IV.2.9**　複素空間では $\mathfrak n_X$ は連接な冪零根基です。各点の近傍で適当な冪が零になるため、逆系は局所的に安定します。[証明](../ANNSUedaBridge/FormalSpaceFull.lean)では、冪の指数を近傍ごとに選べます。

**IV.2.10**　任意の開集合 $U\subset\mathbb C^d$ 上で、$U\times\mathbb C^r$ を零切断に沿って完備化します。[得られる形式複素空間](../ANNSUedaBridge/FormalCylinderProposition.lean)の台は $U$ です。任意の開集合 $V\subset U$ 上の切断環は
$$
\mathcal O(V)[[w_1,\ldots,w_r]]
$$
です。全ての係数は同じ $V$ 上で正則です。各点での可逆性は定数項がそこで零でないことと同値です。変数のイデアルの第 $n+1$ 冪で割ると第 $n$ 次の有限段が得られ、層はこれらの段の逆極限になります。$U$ に Stein 性は仮定しません。

[一点上の形式円板](../ANNSUedaBridge/FormalDiscProposition.lean)では、$r\ge 1$ に対して構造層の茎と大域切断環がともに $\mathbb C[[w_1,\ldots,w_r]]$ になります。次数 $n$ で切り詰めると、収束冪級数環を $(w_1,\ldots,w_r)^{n+1}$ で割った環に同定できます。$r=1$ のとき、点で値が零になる切断のイデアル $(w)$ は非零ですが、冪零根は零です。

```lean
import ANNSUedaBridge.FormalCylinderProposition
import ANNSUedaBridge.FormalDiscProposition

open ANNS.ChapterIV.JetTopology.FormalCylinder
open ANNS.ChapterIV.JetTopology.FormalDisc

#check example_2_10
#check example_2_10_sections
#check example_2_10_local
#check example_2_10_point
#check example_2_10_truncation
```

**IV.2.11**　[`Intrinsic.FCS`](../ANNSUedaBridge/FormalSpaceCategory.lean) は `LocRingSpC` のうち形式複素空間を対象とする充満部分圏です。複素空間の圏からの埋め込み `Intrinsic.embed` は充満忠実です。関手 `Intrinsic.thicken m` は形式複素空間の射に第 $m$ 次の厚化の間の正則写像を対応させます。$i\le m$ のとき `Intrinsic.transition` が第 $i$ 次から第 $m$ 次への自然変換を与えます。

<a id="stein-compacta"></a>

## IV.2.13–15　Stein コンパクトと連接性

[講義ノート611–613頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=629) · [Frisch の定理](../ANNSUedaBridge/FormalIVFrisch.lean) · [切断環](../ANNSUedaBridge/FormalIVSectionRings.lean)

Stein コンパクトの定義に半解析性が必要なのはなぜでしょうか。複素平面内の $K=\{0\}\cup\{1/n:n=1,2,\ldots\}$ にはいくらでも小さな Stein 開近傍があります。ところが、孤立点を一つずつ区別する冪等元から、$K$ に沿う正則関数の芽の環にイデアルの真の昇鎖ができます。[IV.2.13 の例](../ANNSUedaBridge/SteinSequenceChain.lean)は巻末907頁の解答に沿っています。

形式複素空間 $X$ の Stein コンパクト $K$ に対し、$B_K=\varprojlim_n\Gamma(K,\mathcal O_{X^{(n)}})$ とおき、第0段への射影の核を $\mathfrak b_K$ とします。**IV.2.14** によると、$B_K$ はネーター環で、$\mathfrak b_K$ 進位相に関して分離完備です。射影は次の同型を誘導します。
$$
B_K/\mathfrak b_K^{n+1}\simeq\Gamma(K,\mathcal O_{X^{(n)}}).
$$
より大きい Stein コンパクトからの制限は平坦です。$x$ の周りで $K$ を縮めて直極限を取ると茎 $\mathcal O_{X,x}$ が得られます。$x$ が $K$ の内点なら、$B_K$ からこの茎への射も平坦です。

**IV.2.15** は構造層の連接性と全ての茎のネーター性を与えます。この命題だけ使う場合は `ANNSUedaBridge.FormalIVCoherentStalks` を読み込めば足ります。

```lean
import ANNSUedaBridge.FormalIVSectionRings
import ANNSUedaBridge.FormalIVSimultaneous
import ANNSUedaBridge.SteinSequenceChain

open ANNS.ChapterIV.SteinLimit

#check ANNS.ChapterIV.SteinSequence.mini_exercise_2_13
#check Frisch.frisch
#check lemma_2_14
#check proposition_2_15
#check Compact.stein_stage
#check Compact.simultaneous_basis
```

<a id="formal-modules"></a>

## IV.2.16　連接加群と整合系の対応、定理 A・B

**(i) の順方向**　形式複素空間上の連接加群 $F$ を各有限段に引き戻すと連接加群になります。$F$ からそれらの直像の逆極限への標準射は同型です。任意の開集合上で、[各段の両立する切断の族](../ANNSUedaBridge/FormalIVAnalyticSystem.lean) から元の切断が一意に復元できます。

**(i) の逆方向**　各有限段 $X^{(n)}$ 上の連接加群 $F_n$ と両立する遷移を考えます。$n\le m$ のとき、遷移から誘導される
$$
\mathcal O_{X^{(n)}}\otimes_{\mathcal O_{X^{(m)}}} F_m \longrightarrow F_n
$$
が同型であることを仮定します。この[テンソル積の条件](../ANNSUedaBridge/FormalIVTensorTransition.lean)は[各茎で判定](../ANNSUedaBridge/FormalIVTensorTest.lean)できます。各 $F_n$ の直像の逆極限は連接で、その各段への制限から $F_n$ への標準射は同型です。[両方向をまとめた定理](../ANNSUedaBridge/FormalIVAdicCorrespondence.lean)は、有限商の同型が全ての射影と両立することも示します。

**(ii) の定理 A**　第0段が Stein なら、全ての有限段が Stein で、$F$ の各茎は大域切断で生成されます。[大域生成の定理](../ANNSUedaBridge/FormalIVCartanA.lean)では、任意のコンパクト集合の近傍で共通に使える有限個の大域切断も取れます。

**(ii) の定理 B**　同じく第0段が Stein なら、形式複素空間 $X$ 上の連接加群 $F$ は全ての正次数で $H^q(X,F)=0$ を満たします。[高次消滅](../ANNSUedaBridge/FormalIVCartanB.lean)は有限段の結果から逆極限に移る議論を含みます。[定理全体](../ANNSUedaBridge/FormalIVTheorem.lean)を使うには、次のファイルを読み込みます。

```lean
import ANNSUedaBridge.FormalIVTheorem

open ANNS.ChapterIV.SteinLimit.FormalModules

#check theorem_2_16
#check theorem_2_16_i
#check theorem_2_16_i_converse
#check AnalyticFamily.tensor_stalk_iff
#check analytic_complete
#check sections_unique
#check theorem_2_16_ii
#check theorem_2_16_ii_A
#check theorem_2_16_ii_B
#check compact_cartanA
```

<a id="closed-formal"></a>

## IV.2.17　閉形式部分空間

形式複素空間上の連接イデアルは閉形式部分空間を定めます。[構成](../ANNSUedaBridge/FormalConsequencesClosed.lean)では、式 (156) の台、商層の逆像、各点での商環と剰余体を同定します。全段に共通の Stein 開近傍上で切断を持ち上げ、IV.2.15 の茎のネーター性を用います。

```lean
import ANNSUedaBridge.FormalConsequencesClosed

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change

#check proposition_2_17
#check proposition_2_17_with_formula_156
```

<a id="completion"></a>

## IV.2.18　連接イデアルに沿う完備化

[ANNS 本文614–615頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=632) · [Lean の用例](../Examples/FormalSpaces.lean) · [有限ジェットと茎](JET_LIMIT.ja.md)

複素空間 $X$ 上の連接イデアルを $J$、$\mathcal O_X/J$ の台を $Z$、包含写像を $j:Z\hookrightarrow X$ とし、$Z$ 上で次の層を考えます。

$$
\widehat{\mathcal O}_{X,J}=\varprojlim_n j^{-1}(\mathcal O_X/J^{n+1}).
$$

[IV.2.18](../ANNSUedaBridge/FormalAdicProposition.lean) により、この層を構造層とする $Z$ は形式複素空間です。$J$ が根基イデアルであるという仮定は要りません。$X$ への自然な射は各点 $p\in Z$ で単射 $\mathcal O_{X,p}\hookrightarrow(\widehat{\mathcal O}_{X,J})_p$ を誘導します。

```lean
import ANNSUedaBridge.FormalAdicProposition
import ANNSUedaBridge.FormalSpaceCofinal

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace

#check proposition_2_18
#check inclusion_injective
#check projectMap_closed
#check projectMap_over
#check intrinsic_radical
#check intrinsic_near
#check intrinsic_eq_ker
```

- $J^{n+1}$ で定まる各有限次近傍から完備化への[閉埋め込み](../ANNSUedaBridge/FormalSpaceClosedJets.lean)があります。これらの埋め込みは[有限段の間の射と可換](../ANNSUedaBridge/FormalSpaceCocone.lean)で、`inclusionMap` との合成は[元の $X$ への射](../ANNSUedaBridge/FormalSpaceFiniteOver.lean)に一致します。
- 完備化した構造層の茎から第 $n$ 次近傍の茎への射影の核を $K_{n,p}$ とすると、[内在的消滅イデアル](../ANNSUedaBridge/FormalSpaceRadical.lean)は $\sqrt{K_{n,p}}$ です。$n$ を固定すれば、このイデアルのある冪が射影の核に入り、[冪の指数を点 $p$ の近傍で一様に選べます](../ANNSUedaBridge/FormalSpaceCofinal.lean)。$J_p$ が根基イデアルなら、$p$ での内在的消滅イデアルは $K_{0,p}$ に一致します。

`inclusion_injective` が扱う単射の終域は **完備化した構造層の茎** です。その茎から局所環の完備化への自然な写像もあります。[IV.2.20](JET_LIMIT.ja.md) には、この二つ目の写像が全射にならない例があります。

<a id="coherent-completion"></a>

## IV.2.19　連接加群の完備化

コードのコメントで IV.2.17 と記した完備化の切断や有限段の構成は、本文の IV.2.19 直前の説明に対応します。[IV.2.17](#closed-formal) 本体は閉形式部分空間に関する命題です。

$X$ 上の連接加群 $F$ を完備化すると、IV.2.18 の形式複素空間上の連接加群が得られます。完備化は連接加群の短完全列を保ちます。$j^{-1}J$ の像で生成されるイデアルを $\widehat J$ とすると、次の自然同型があります。

$$
\widehat F\simeq\widehat{\mathcal O}_{X,J}\otimes_{j^{-1}\mathcal O_X}j^{-1}F,\qquad
\widehat F/\widehat J^{n+1}\widehat F\simeq j^{-1}(F/J^{n+1}F).
$$

二つ目の同型は各段への射影および段の間の写像と両立します。$Z$ の各点では $X$ への自然な射が茎に誘導する射は平坦です。[連接加群の圏での完備化関手](../ANNSUedaBridge/FormalConsequencesCompletion.lean)と[自然性まで含む命題](../ANNSUedaBridge/FormalConsequencesProposition.lean)には、次の宣言を使えます。

```lean
import ANNSUedaBridge.FormalConsequencesProposition

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace

#check proposition_2_19
#check coherentCompletion
#check coherentTensorIso
#check proposition_2_19_natural
```

<a id="jets"></a>

## IV.2.1・3・21・23・25–26　有限ジェットと形式ジェット

[第 $n$ ジェット](../ANNSUedaBridge/FiniteModelProposition.lean)は $J^{n+1}$ で定まる複素空間で、[形式ジェット](../ANNSUedaBridge/FormalJetFunctorProposition.lean)は $J$ に沿う完備化です。どちらもモデルの射に対して関手的です。各有限段から形式ジェットへの射はこの作用と両立し、モデルの同型は有限段と形式ジェットの同型を同時に与えます。IV.2.25 の構成では、[有限段からの写像の両立](../ANNSUedaBridge/FormalColimitProposition.lean)を開集合上の切断で確かめます。

[IV.2.23](../ANNSUedaBridge/FormalAmbientMonoProposition.lean) では同じ複素空間上で零点集合の等しい二つの連接イデアルを扱います。もとの空間への自然な射と可換な完備化の同型は一意に存在します。有限ジェット自体が同型である必要はありません。

```lean
import ANNSUedaBridge.FiniteModelProposition
import ANNSUedaBridge.FormalJetFunctorProposition
import ANNSUedaBridge.FormalAmbientMonoProposition

open ANNS.ChapterIV
open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change

#check ANM.jet
#check ANM.proposition_2_3
#check ANM.formalJet
#check FormalSpace.Support.proposition_2_23
#check FormalSpace.Support.proposition_2_23_unique
#check FormalSpace.Colimit.isColimit
#check ANM.proposition_2_25
#check ANM.proposition_2_26
#check ANM.proposition_2_26_iso
```

<a id="finite-topology"></a>

## IV.2.27 · 有限ジェットのコホモロジーと自然な位相

[ANNS p. 619](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=637) · [`natural_2_27`](../ANNSUedaBridge/JetNeighborhoodProposition.lean#L70)

被約中心がコンパクトな近傍モデル上の連接層を考えます。各有限ジェットのコホモロジーは全次数で有限次元かつ Hausdorff です。この位相は、周囲の空間上の商層に対する (218) の自然な位相と一致します。 中心の近傍の有限 Stein 被覆すべての Čech 商から定まる局所凸終位相について、制限写像 (282) は連続です。

`derivedEquiv` は中心上のジェットと周囲の空間上で I^(μ+1) による商をとった層のコホモロジーを比較します。周囲の空間が非コンパクトでも商層の台がコンパクトなので、Cartan–Serre の有限性定理を適用できます。 共終族を指定すると、`natural_eq_germ` は近傍上のコホモロジーに (218) の位相を入れて得られる終位相と `proposition_2_27` の位相の一致を示します。固定したモデルでの共終列の存在には `realized_topology` を使えます。

```lean
import ANNSUedaBridge.JetNeighborhoodRange

#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_2_27
#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_eq_germ
#check ANNS.ChapterIV.SteinLimit.JetCohomology.realized_topology
#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_27
#check ANNS.ChapterIV.SteinLimit.JetCohomology.continuous_rho
#check ANNS.ChapterIV.SteinLimit.JetCohomology.jet_intrinsic
#check ANNS.ChapterIV.SteinLimit.JetCohomology.derivedEquiv
```

<a id="formal-cohomology"></a>

## IV.2.28 · 形式コホモロジーの有限ジェットによる射影極限表示

[ANNS p. 619](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=637) · [`proposition_2_28`](../ANNSUedaBridge/JetCohomologyProposition.lean#L48)

被約中心がコンパクトな近傍モデル上の連接層 F について、F の完備化のコホモロジーは、各有限ジェットのコホモロジー群の射影極限と複素線形に同型です。0 次を含む全次数で成り立ち、指定イデアルの根基性は要りません。固定したモデル上の連接層の射について自然です。

整合する列で書いた同型は `linear_283`、その列からの一意な復元は `unique_formal_class` です。複素ベクトル空間の圏での射影極限には `module_283` を使います。`module_283_rho` で各成分への射影と制限写像 (282) との両立を、`natural_283` で連接層に関する自然性を確認できます。ここでは位相同型までは主張しません。

```lean
import ANNSUedaBridge.JetComparisonFamilies
import ANNSUedaBridge.JetCohomologyProposition

#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_28
#check ANNS.ChapterIV.SteinLimit.JetCohomology.equation_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.linear_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.unique_formal_class
#check ANNS.ChapterIV.SteinLimit.JetCohomology.module_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_283
#check ANNS.ChapterIV.SteinLimit.JetCohomology.module_283_rho
#check ANNS.ChapterIV.SteinLimit.JetCohomology.coefficient_quotient
#check ANNS.ChapterIV.SteinLimit.JetCohomology.derived_283
```

<a id="formal-kernel"></a>

## IV.2.29 · 形式完備化への制限の核と有限ジェットの核の共通部分

[ANNS p. 620](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=638) · [`definition_2_29`](../ANNSUedaBridge/JetKernelDefinition.lean#L70)

被約中心がコンパクトな近傍モデル上の連接層に対し、完備化への制限の核 Kfor を定義します。どのコホモロジー次数でも、全有限ジェットへの制限の核の共通部分に一致します。中心上では複素部分空間の等式を、近傍にわたる順極限上では加法部分群の等式を示します。

個々の類が消えるかを確かめるには `rhoHat_zero_iff` を使います。近傍の順極限から始める場合は `germIso` と `equation_284_germs`、各有限ジェットとの両立性には `germRhoHat_proj` を使います。

```lean
import ANNSUedaBridge.JetKernelGerms

#check ANNS.ChapterIV.SteinLimit.JetCohomology.definition_2_29
#check ANNS.ChapterIV.SteinLimit.JetCohomology.Kfor
#check ANNS.ChapterIV.SteinLimit.JetCohomology.equation_284
#check ANNS.ChapterIV.SteinLimit.JetCohomology.equation_284_germs
#check ANNS.ChapterIV.SteinLimit.JetCohomology.rhoHat_zero_iff
#check ANNS.ChapterIV.SteinLimit.JetCohomology.germIso
```

<a id="kernel-stabilization"></a>

## IV.2.30 · 形式完備化への制限の核が有限段で決まる条件

[ANNS p. 620](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=638) · [`natural_2_30_i`](../ANNSUedaBridge/JetNeighborhoodRange.lean#L53)

被約中心がコンパクトな近傍モデル上の連接層を考えます。q 次コホモロジーが有限次元なら、十分高い有限段で制限の核は Kfor に一致し、Kfor による商から像への誘導写像は位相線形同型です。無限次元なら各有限段の核は非零ですが、完備化への制限が単射なら核の共通部分は零です。非 Hausdorff の場合、Kfor は非零です。

IV.2.27 の有限 Stein 被覆から定まる局所凸終位相を使います。(i) で像には部分空間位相を入れます。(ii) の各段の核が非零であることに Hausdorff 性は要りません。 同じモデルの共終族を指定して得られる自然位相で使う場合は `natural_2_30_i` と `natural_2_30_iii` が対応します。

```lean
import ANNSUedaBridge.JetNeighborhoodRange

#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_2_30_i
#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_30_ii
#check ANNS.ChapterIV.SteinLimit.JetCohomology.natural_2_30_iii
#check ANNS.ChapterIV.SteinLimit.JetCohomology.proposition_2_30_i
#check ANNS.ChapterIV.SteinLimit.JetCohomology.stable_kernel
```

<a id="picard-completion"></a>

## IV.6.9 · 近傍の芽の Picard 群と完備化

[ANNS p. 652](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=670) · [`equation_304`](../ANNSUedaBridge/PicardNeighborhoodIso.lean#L54)

被約中心 Z がコンパクトな解析的近傍モデル (X, I) を固定します。開近傍の Picard 群の順極限を、近傍上の単元層の H¹ の順極限、H¹(Z, j⁻¹ O_X^×) および Pic(Z, j⁻¹ O_X) と同定します。完備化は形式完備化の Picard 群への準同型を定め、コホモロジーでは単元層の写像から誘導されます。

式 (304) の係数には、Z に沿う周囲の収束する芽を保ちます。指定イデアル I は根基イデアルとは限りません。`picardToLimit_apply` は開近傍上の代表元に対する比較、`rho_line` はその形式的な引き戻しを与えます。モデル全体にある可逆層では、`rho_completed` が IV.2.19 の射影極限による完備化の類と同定します。`rho_pic` は完備化準同型が環付き空間の写像による引き戻しと一致することを示します。完備化準同型の単射性・全射性は主張しません。 懸垂への応用は [IV.7.3](SUSPENSION.ja.md) を参照してください。

```lean
import ANNSUedaBridge.PicardCompletionMap

#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.equation_304
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.equation_304_pic
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.picardToLimit
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.picardToLimit_apply
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.rho
#check ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter.equation_305
```

<a id="primitives"></a>

## V.4.7・8　多重調和な原始コチェイン

[ANNS 本文728–730頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746) · [Lean の用例](../Examples/UedaPrimitives.lean) · [上田理論](UEDA.ja.md)

有限型の場合の上田の定理の証明で使う二つの補題です。Lean の宣言は第III章の名前空間にあり、講義ノートの番号 `V.4.7` と `V.4.8` で検索できます。

```lean
import ANNS.ChapterIII.FlatLinePrimitive
import ANNS.ChapterIII.JetPrimitive

#check ANNS.ChapterIII.FlatPrimitive.lemma_4_7
#check ANNS.ChapterIII.NormalJet.Patches.lemma_4_8
#check ANNS.ChapterIII.NormalJet.Patches.lemma_4_8_prescribed
```

**V.4.7**　コンパクト Kähler 多様体上のユニタリ平坦な正則直線束をとり、平坦な枠に従属する開被覆を選びます。正則 Čech 1 コサイクル $a$ を与えると、[`lemma_4_7`](../ANNS/ChapterIII/FlatLinePrimitive.lean) により、第 $i$ 番目の枠で $\rho_{ij}h_j-h_i=a_{ij}$ を満たす多重調和関数 $h_i$ が得られます。最初の用例では、この等式と滑らかさを `Primitive` から取り出します。

**V.4.8**　滑らかなコンパクト Kähler 超曲面に沿って適合積座標を選び、ユニタリな遷移をもつ位数 $\mu$ の定義関数系とユニタリ平坦な係数をとります。$0\le k\le\mu$ とし、正則 1 コチェイン $a$ の余境界が法方向に $k+1$ 次以上で消えるとします。[`lemma_4_8`](../ANNS/ChapterIII/JetPrimitive.lean) は式 (366) の多項式

$$
h_i(z_i,w_i)=\sum_{p+q\le k} c_{i,p,q}(z_i)\,w_i^p\,\overline{w_i}^{\,q}
$$

を与えます。各係数は多重調和で、誤差 $a-\delta h$ は中心上の重なりに含まれる各コンパクト集合の近傍で $O(|w_i|^{k+1})$ です。中心上で多重調和な原始コチェインをすでに選んでいるときは、`lemma_4_8_prescribed` でそれを定数項に指定できます。二つ目の用例は `Conclusion.prescribed` と `Conclusion.bound` から定数項と誤差評価を取り出します。
