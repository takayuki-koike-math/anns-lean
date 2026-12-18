# 閉解析的部分空間と複素空間

ANNS v1.2 pp.415–418 の III.2.27–32 と式 (154)–(156) を `ANNS.ChapterIII.ComplexSpaces` から利用できる。[短い利用例](../Examples/ComplexSpaces.lean) と [番号別の一覧](CHAPTER_III_LOOKUP.md) も参照。ここでの宣言名は `ANNS.ChapterIII.ComplexGeometry` を開いたもの。

## 解析的集合と方程式

`Atlas.AnalyticSubset` は Oka の有限個の局所方程式による定義を用いる。`Atlas.formula_154` は点ごとの条件を集合の等式に直す。`Atlas.equations` は方程式で生成するイデアルを制限した構造層の部分加群として作る。`Atlas.equations_coherent` は構造層の連接性 III.2.5 と III.1.43 を使う。

`A.vanishing S` は S 上で消える切断すべてのイデアル。`Atlas.equations_le` が生成イデアルからの包含を与える。消滅イデアルの各茎の根基性は `Atlas.radical_stalk`、集合の和に対する茎の共通部分は `Atlas.idealStalk_union`。消滅イデアルの連接性には `Atlas.coherent_ideal` から Oka の局所有限生成を使う。`Atlas.DoublePoint.strict` が二つのイデアルの違いを具体的に示す。

## 式 (156) を利用する

`J : DefiningIdeal R` は II.3 の複素局所環付き空間 R の構造層の部分加群を持つ。各切断環のイデアルは `J.onOpen`、茎のイデアルは `J.atPoint`、台は `J.support`、閉部分空間は `J.object`、包含射は `J.inclusionMap`。

- `J.support_eq` が台を加群層の余核の茎が零でない点で特徴づける。閉性は任意のイデアルで成立。`DefiningIdeal.analytic_support` と `J.isComplexSpace` の仮定は局所有限生成で足り、連接性からは `h.1` で取り出せる。
- `J.ring D` の元は商環 𝒪ₓ/Iₓ の元を各点に与え、各点の近傍で周囲の空間の切断から持ち上げられる族。`J.section_lift` は近傍を縮めることを明記している。
- `J.quotient_sections U` は商前層の U 上の環を 𝒪(U)/I(U) と同一視。`J.quotientIso` はその層化と直像を比較し、`J.restrictionIso` は逆像との比較。随伴と射影の両立は `J.restrictionIso_project`。
- `J.stalkQuotient`、`J.maximalIdeal`、`J.residueField` は茎・極大イデアル・剰余体の比較。`J.reduced_iff` は台上の茎のイデアルがすべて根基イデアルであることと被約性の同値。
- `J.universal` は周囲への射が J の切断を零に送ることと、閉部分空間を通る分解の存在と一意性の同値。`J.lift_comp` が合成を計算する。`IsSubmanifold.closedIso_comp` で通常の複素部分多様体の包含に戻せる。
- `ClosedChart.iso` と `ClosedChart.iso_comp` は開チャートへの引き戻し。`LocalComparison.iso` はある開集合で二つのイデアルの茎が一致すれば、その上の商が同型になることを表す。

## 例と境界事例

| 原文 | Lean の入口 | 得られること |
|---|---|---|
| III.2.29–30 | `definition_2_29`, `remark_2_30` | 局所的な商モデルと局所コンパクト性。次元 0 を含む |
| III.2.31(i) | `example_2_31_i`, `example_2_31_i_submanifold` | 零イデアルと法線座標。Mini-Exercise III.2.8 の両方の結果を使用 |
| III.2.31(ii) | `Atlas.DoublePoint.example_2_31_ii`, `double_formula` | 同じ一点に二つの構造。ε の係数は代表関数の原点での微分 |
| III.2.31(iii) | `Node.example_2_31_iii`, `Node.singular_iff`, `Node.vanishing` | (zw) = (z) ∩ (w) と二本の軸の消滅イデアル。被約で原点だけが特異 |
| III.2.32 | `Atlas.PlaneAnalytic.example_2_32`, `no_accumulation` | III.1.38 の閉集合の非解析性と平面領域での集積点の排除 |

`EuclideanGerm.equivalence_germ` は ANNS の切断で表した芽を Oka の正則関数芽に移す。交点の素イデアルの計算は `Oka.Grauert.Coordinate.kernel` に帰着している。二重点の茎は mathlib の `DualNumber ℂ` と多項式環の商の両方へ移せる。`polynomial_parameter` が変数の像を固定する。

[公理・依存検査](../Verification/ComplexSpacesAudit.lean) では商構成と連接性の証明を分けて検査する。
