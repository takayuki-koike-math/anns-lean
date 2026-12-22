# III.2.72　特異点解消の塔と局所的な分解

[English](RESOLUTION.md) · [第III章](CHAPTER_III.ja.md) · [仮定一覧](ASSUMPTIONS.ja.md) · [ANNS v1.2 本文442頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=460)

**任意の被約複素空間**に [`theorem_2_72_ordered`](../ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean) を使えます。仮定は `IsComplexSpace R` と `Reduced R` の二つです。複素多様体からの固有改変 $π:T\to R$ が得られ、正則部分上では同型になります。特異集合の逆像に被約構造を入れると、空集合も許して単純正規交差の超曲面になります。大域的な埋め込みを指定する必要はありません。

## 空間全体に共通する一つの解消

```lean
import ANNS.ChapterIII.SyncOrderedResolutionTheorem
import ANNS.ChapterIII.SyncExactChanges
import ANNS.ChapterIII.SyncChangedSingular

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

example {R : LocRingSpC} (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Nonempty (ResolvedFamily π) :=
  ResolvedFamily.exists_family h hr

#check theorem_2_72_ordered
#check finite_ordered_of_compact_singular
#check OrderedBlowups.exact_changes
#check ResolvedFamily.change_loci
#print axioms theorem_2_72_ordered
```

各ブローアップの中心は特異集合の上にある滑らかな閉部分空間です。有理数を各段のラベルに使い、空間全体で一つの順序を定めます。任意の相対コンパクト開集合 $U$ について、**同じ射**を $U$ の全逆像に制限します。そこで非自明に作用する段は有限個で、大域的な各段の制限をもとの順に使った有限分解が得られます。これが原文442頁の局所有限性です。

| 必要な結果 | 宣言 |
| --- | --- |
| 射と順序付きのブローアップをまとめて得る | [`ResolvedFamily.exists_family`](../ANNS/ChapterIII/SyncResolvedFamily.lean) |
| 中心が $U$ の逆像と交わる段をすべて順に並べる | `theorem_2_72_ordered` |
| $U$ 上で非同型になる段だけを残して分解する | [`OrderedBlowups.exact_changes`](../ANNS/ChapterIII/SyncExactChanges.lean) |
| 各段が非同型になる場所は閉集合の局所有限族をなし、その和集合が特異集合に一致する | [`ResolvedFamily.change_loci`](../ANNS/ChapterIII/SyncChangedSingular.lean) |
| 特異集合がコンパクトな場合に射全体の有限分解を得る | `finite_ordered_of_compact_singular` |

例えば Cartier 因子のブローアップは中心が空でなくても同型になり得ます。したがって、中心が現れる段の数と非同型の段の数は区別します。

**点ごとの重複度**　順序付き解消を一つ固定します。[`ResolvedFamily.maxMultiplicity`](../ANNS/ChapterIII/SyncSingularMultiplicity.lean) は、特異集合のイデアルを引き戻し、正規交差の局所成分に沿う重複度の最大値を各ファイバー上で取ります。最大値は実現され、正則点であることと最大値が零であることが同値です。この関数は上半連続で、各自然数 m に対して値が m を超える点は解析的部分集合をなします。[`ResolvedFamily.max_in_charts`](../ANNS/ChapterIII/SyncMultiplicityTest.lean) により適合座標で上界を判定できます。これらは `import ANNS.ChapterIII.ResolutionMultiplicity` で使えます。

**v0.73.0 以前の利用者へ**　証明の引数に `Resolution.DesingularizationInput` が入っていないか確認してください。この命題の否定は v0.74.0 で証明済みです。この引数を取る補題は含意としては正しくても、前提を満たせないため、そこから目的の結論を得ることはできません。定理の引数は `#print axioms` に出ないので、`#check` で型を確認してください。

## 特異集合の各連結成分がコンパクトな場合

被約複素空間 $R$ の特異集合を $S$ とします。$S$ の各連結成分がコンパクトなら、[`resolve_compact_components`](../ANNS/ChapterIII/LocalBlowCompactComponents.lean) により、滑らかな中心のブローアップを自然数順に並べた**一つの塔**で全体を解消できます。得られる固有改変の始域は非特異で、正則部分上では同型となり、$S$ の逆像は単純正規交差です。

$S$ 全体は非コンパクトでも構いません。$R$ の次元にも、各成分の近くで使う有限列の長さにも一様な上界は不要です。どの相対コンパクトな開集合の上でも非自明な段は有限個です。

```lean
import ANNS.ChapterIII.LocalResolutionSeries
import ANNS.ChapterIII.LocalResolutionDifference

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check IdentityGluing.Neighbourhoods.resolve_compact_components
#check IdentityGluing.Neighbourhoods.desingularize_compact_components
#check LocalBlowups.tower_iff_compact_components
#check LocalBlowups.strict_difference
#check LocalBlowups.two_not_one
#check LocalBlowups.essential_limit
#check LocalBlowups.crossings_dimension
```

[すでに与えられた固有改変](LOCAL_RESOLUTION_DIFFERENCE.ja.md) $\pi$ については `tower_iff_compact_components` が使えます。$W$ の外で同型であることなどを含む `Over π W` と、$W$ の各連結成分のコンパクト性を仮定します。このとき、$\pi$ が自然数順の一つの塔で表せることと、各相対コンパクト開集合上で有限列に分解できることは同値です。分解は開集合ごとに異なっても構いません。

## 二つの塔が必要な例

[旧入力への反例の曲面](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)の特異集合は連結かつ非コンパクトです。[`strict_difference`](../ANNS/ChapterIII/LocalBlowDifference.lean) は、自然数順の一つの塔では非特異化できないこの曲面にも、局所的に有限列に分解できる非特異空間からの固有改変を与えます。[`two_not_one` と `essential_limit`](../ANNS/ChapterIII/LocalBlowLimit.lean) は、第一の塔の極限から第二の塔を始めれば非特異化できることを示します。この例では第一の塔を有限列に置き換えることはできません。

さらに $S$ に含まれる解析的部分集合 $W$ の各連結成分がコンパクトで、$S$ のうち $W$ の外の各点で正規交差表示があり、局所次元が $n$ 以下とします。[`crossings_dimension`](../ANNS/ChapterIII/LocalBlowBounded.lean) により、$n+1$ 個の塔で非特異化できます。[複数の塔の用例](../Examples/LocalResolutionSeries.lean)では正則部分上の同型と局所有限性も扱います。複数の塔による結果では全逆像の単純正規交差性は主張していません。

## 任意のコンパクト集合の近傍での有限解消

`u : IsComplexSpace R`、`v : Reduced R`、`k : IsCompact K` を用意します。R もその特異集合も非コンパクトで構いません。[`Marked.CompactPart.finite_near u v k`](../ANNS/ChapterIII/SamuelNearFinite.lean) は $K$ 全体を含む一つの開近傍での有限解消を与えます。さらに特異集合のイデアルを主化する対数的解消も得られます。特異集合の全逆像は単純正規交差となります。

```lean
import ANNS.ChapterIII.CompactPartResolution
import ANNS.ChapterIII.LocalResolutionFactors
import ANNS.ChapterIII.LocalResolutionSNC

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.CompactPart.finite_near
#check Marked.CompactPart.finite_window
#check Marked.CompactPart.uniform_log
#check LocalBlowups.factored_any_iff
#check LocalBlowups.Compatible.finite_smoothing
#check LocalBlowups.Compatible.log_singular
#check LocalBlowups.LogModification.formula
```

- 閉包がコンパクトな開集合を指定する場合は `finite_window` が使えます。[`log_open`](../ANNS/ChapterIII/SamuelNearEnlarge.lean) では、その開部分空間の特異集合の像が R 内でコンパクトな閉包をもつことだけで十分です。
- [`uniform_log`](../ANNS/ChapterIII/SamuelNearUniform.lean) は $K$ と正則部分全体を含む開集合上で一つの対数的解消を選びます。R への開埋め込みで特異集合の像がこの $K$ に含まれるものには、選んだ解消を引き戻して使えます。ブローアップの段数の上界も共通に取れます。[用例](../Examples/CompactPartResolution.lean)も参照してください。

## 局所的な解消をいつ貼り合わせられるか

一つの固有改変 $π$ に対し、[`LocalBlowups.OnOpens`](../ANNS/ChapterIII/LocalBlowOpens.lean) は、各相対コンパクト開集合の上で $π$ の制限が有限回のブローアップの合成となることを要求します。ブローアップの段数と順序は開集合に応じて選べます。[`factored_any_iff`](../ANNS/ChapterIII/LocalBlowAny.lean) はこの条件と、各コンパクト集合上で段数を抑える定式化との同値を与えます。

[`Compatible.log_singular`](../ANNS/ChapterIII/LocalBlowGlobal.lean) には、被約複素空間の局所的な改変の空でない族で、次の三条件を満たすものを与えます。

1. 各改変の底空間となる開集合が R 全体を覆う。
2. 任意の二つの開集合をともに含む第三の開集合がこの族にあり、その上の最終射を制限すると、元の二つの最終射が得られる。[`Chart.Included`](../ANNS/ChapterIII/LocalBlowIncluded.lean) は、R 上の開埋め込みによって小さい側の始域をその領域の全逆像と同一視します。
3. 各射がその開部分空間の特異集合のイデアルに対する対数的解消を与える。

このとき各射を制限にもつ一つの大域的な固有改変が得られ、始域は非特異で、特異集合の全逆像は単純正規交差になります。[`LogModification.formula`](../ANNS/ChapterIII/LocalBlowLog.lean) は式 (168) の有効 Cartier 因子の一意存在を与えます。条件3を有限段への分解と始域の非特異性に緩めると、[`Compatible.finite_smoothing`](../Examples/LocalResolutionFactors.lean) によって非特異化が得られます。[単純正規交差まで得る場合の用例](../Examples/LocalResolutionSNC.lean)もあります。

**一般の定理との関係**　コンパクト集合ごとに独立に解消を選ぶだけでは、条件2の両立性は保証されません。一つの $K$ についての段数の一様性からも、$K$ を変えたときの両立性は従いません。`theorem_2_72_ordered` は、共通の順序と両立する制限を構成するので、利用者が局所的な射の族を指定する必要はありません。

## 特異集合がコンパクトな場合

```lean
import ANNS.ChapterIII.SamuelCompactResolution
import ANNS.ChapterIII.NaturalTowerCounterexample

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.Samuel.compact_singular_resolution
#check Marked.Samuel.compact_resolution
#check Marked.Samuel.compact_input
#check Marked.Samuel.separated_pieces
#check NaturalTower.Sheets.counterexample
#check NaturalTower.Sheets.not_desingularizationInput
```

被約複素空間 R に対し、`u : IsComplexSpace R`、`v : Reduced R`、`c : IsCompact (singular R)` を用意します。R 自身は非コンパクトでもよく、特異点が孤立している必要もありません。大域的な埋め込みや埋め込み次元の一様上界、特異点の型の指定は不要です。

[`Marked.Samuel.compact_singular_resolution u v c`](../ANNS/ChapterIII/SamuelSaturateResolution.lean) の結論は [`Monomial.Separation.FiniteResolution R`](../ANNS/ChapterIII/SeparationResolution.lean) です。特異集合の上に滑らかな閉中心をとり、有限回のブローアップで複素多様体からの固有改変を構成します。正則部分の上では同型となり、特異集合の逆像は単純正規交差となります。

| 適用する状況 | 使う宣言 |
| --- | --- |
| R がコンパクト | `[CompactSpace R.space]` のもとで `Marked.Samuel.compact_resolution u v` |
| この R に対する塔が必要 | [`Marked.Samuel.compact_input u v c`](../ANNS/ChapterIII/SamuelComponentTest.lean) が非特異な空間、写像、塔の存在を与えます。これを全空間についての旧入力 `DesingularizationInput` に渡すことはできません。 |
| 高々可算な互いに素な開集合に分割でき、各部分の特異集合がコンパクト | [`Marked.Samuel.separated_pieces`](../ANNS/ChapterIII/SamuelComponentPieces.lean) が `Parallel.Resolved R` を与えます。各部分の段数は異なって構いません。 |
| 特異集合の各コンパクト部分集合の近くで有限段階で単純正規交差に達して安定する列がある | [有限段階からの判定](STATIONARY.ja.md)にその列を使えます。 |

[特異集合がコンパクトな場合の用例](../Examples/SamuelCompactResolution.lean)と[ほかの十分条件](CHAPTER_III.ja.md#主化と特異点解消)も参照してください。

[旧入力を取る宣言と移行先の完全名](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)

## 何に対する反例か

[旧入力](../ANNS/ChapterIII/DesingularizationInput.lean)では、**任意の被約複素空間**について、その空間全体で全段を一つの自然数列に並べた塔の存在を要求していました。原文には各相対コンパクト開集合の上で非自明な段が有限個となる局所有限性が記されていますが、全体での段の順序を自然数順に限定する条件は明記されていません。

[反例](../ANNS/ChapterIII/NaturalCounterexample.lean)は、ℂ³ の二つのグラフ

$$
z=0, \qquad z=y^2-x\varphi(x)^2
$$

の和に被約構造を入れた空間です。各非負整数 $n$ で位数が $n$ となる整関数 $\varphi$ を選ぶと、接触次数が増大します。[`NaturalTower.Sheets.counterexample`](../Examples/NaturalTowerCounterexample.lean) は、この空間には旧入力の形の塔で非特異な空間から来るものが存在しないことを示します。この曲面を[二つの塔で非特異化する構成](LOCAL_RESOLUTION_SERIES.ja.md)も収録しています。`theorem_2_72_ordered` は全段を自然数順に並べる必要がないので、この曲面にも適用できます。

## 以前の利用箇所の移行

`remark_2_72` の代わりに `theorem_2_72_ordered` を使ってください。特異集合がコンパクトなときの `finite_desingularization` からは `finite_ordered_of_compact_singular` に移行できます。結論の型が異なるので、新しい定理から必要な性質を取り出します。旧入力 `DesingularizationInput` の証明は得られません。次の7項目では、[正則部分の積分からの直接証明](CHAPTER_III.ja.md#integration-current)などにより旧入力なしで利用できます。検索用 HTML では次の宣言名で探せます。

| ANNS | 宣言名 |
| --- | --- |
| III.2.96 | `theorem_2_96_direct` |
| III.2.98 | `remark_2_98_hom_direct` |
| III.2.99 | `theorem_2_99_direct` |
| III.2.103 | `theorem_2_103_direct` |
| III.2.139 | `lemma_2_139_direct` |
| III.2.142 | `Intersection.formula_198` |
| III.2.144 | `Intersection.divisorPair_symm` |

III.2.71 の[複素多様体上の連接イデアルの主化](ASSUMPTIONS.ja.md#local-principalization)は、従来どおり原文の仮定から任意次元で得られます。
