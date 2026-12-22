# 形式複素空間と多重調和な原始コチェイン

[English](FORMAL_SPACES.md) · [形式複素空間](#formal-spaces) · [完備化](#completion) · [多重調和な原始コチェイン](#primitives) · [ビルドと利用](../README.ja.md#ビルドと利用)

複素空間は、非被約であっても形式複素空間です。Lean では `IsComplexSpace R` の証明を `Intrinsic.example_2_9` に渡すと、この結果が使えます。連接イデアルを指定し、その零点集合に沿って完備化する場合は [IV.2.18 の収録範囲](#completion)をご覧ください。

<a id="formal-spaces"></a>

## IV.2.7–9・11　形式複素空間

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

**IV.2.8**　`Intrinsic.stage R m` が第 $m$ 次の厚化です。第 0 次の厚化は被約です。この項目では空間と構造層の記法を収録しています。一般の加群の切り詰めと Stein 性に関する記法は含みません。

**IV.2.9**　複素空間では $\mathfrak n_X$ は連接な冪零根基です。各点の近傍で適当な冪が零になるため、逆系は局所的に安定します。[証明](../ANNSUedaBridge/FormalSpaceFull.lean)では、冪の指数を近傍ごとに選べます。

**IV.2.11**　[`Intrinsic.FCS`](../ANNSUedaBridge/FormalSpaceCategory.lean) は `LocRingSpC` のうち形式複素空間を対象とする充満部分圏です。複素空間の圏からの埋め込み `Intrinsic.embed` は充満忠実です。関手 `Intrinsic.thicken m` は形式複素空間の射に第 $m$ 次の厚化の間の正則写像を対応させます。$i\le m$ のとき `Intrinsic.transition` が第 $i$ 次から第 $m$ 次への自然変換を与えます。

<a id="completion"></a>

## IV.2.18　連接イデアルに沿う完備化

[ANNS 本文614–615頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=632) · [Lean の用例](../Examples/FormalSpaces.lean) · [有限ジェットと茎](JET_LIMIT.ja.md)

複素空間 $X$ 上の連接イデアルを $J$、$\mathcal O_X/J$ の台を $Z$、包含写像を $j:Z\hookrightarrow X$ とし、$Z$ 上で次の層を考えます。

$$
\widehat{\mathcal O}_{X,J}=\varprojlim_n j^{-1}(\mathcal O_X/J^{n+1}).
$$

**部分形式化です。** [`FormalSpace.object`](../ANNSUedaBridge/FormalSpaceResidue.lean) はこの層を構造層とする複素局所環付き空間を与えます。$X$ への自然な射 `inclusionMap` は、各点 $p\in Z$ で単射 $\mathcal O_{X,p}\hookrightarrow(\widehat{\mathcal O}_{X,J})_p$ を誘導します。この完備化が一般に [IV.2.7](#formal-spaces) の二条件を満たすことまでは示していません。

```lean
import ANNSUedaBridge.FormalSpaceCofinal

open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace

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
