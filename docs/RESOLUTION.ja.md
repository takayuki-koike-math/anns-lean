# III.2.72　特異集合がコンパクトな場合の有限解消と旧入力への反例

[English](RESOLUTION.md) · [第III章](CHAPTER_III.ja.md) · [仮定一覧](ASSUMPTIONS.ja.md) · [ANNS v1.2 本文442頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=460)

**v0.73.0 以前の利用者へ**　証明の引数に `Resolution.DesingularizationInput` が入っていないか確認してください。今回、この命題の否定を証明しました。この引数を取る補題は含意としては正しくても、前提を満たせないため、そこから目的の結論を得ることはできません。定理の引数は `#print axioms` に出ないので、`#check` で型を確認してください。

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

## 特異集合がコンパクトな場合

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

の和に被約構造を入れた空間です。各非負整数 $n$ で位数が $n$ となる整関数 $\varphi$ を選ぶと、接触次数が増大します。[`NaturalTower.Sheets.counterexample`](../Examples/NaturalTowerCounterexample.lean) は、この空間には旧入力の形の塔で非特異な空間から来るものが存在しないことを示します。非特異な空間からの固有改変そのものや、ほかの順序を許す局所有限な構成の存在は別の問題です。この反例だけで原文の III.2.72 の一般形の成否は判断できません。

## 以前の利用箇所の移行

III.2.72 で `remark_2_72` や `finite_desingularization` を旧入力とともに使っていた場合には、対象空間に即した上の定理を選んでください。次の7項目では、[正則部分の積分からの直接証明](CHAPTER_III.ja.md#integration-current)などにより旧入力なしで利用できます。検索用 HTML では次の宣言名で探せます。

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
