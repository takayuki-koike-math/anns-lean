# ANNS Lean

小池貴之の[講義ノート ANNS v1.2](https://tkoike.com/lecture/komaba2026/#notes) の番号から、対応する Lean 4 の定理、仮定、使い方を調べられます。

[English](README.md) · [第I章の早見表](docs/CHAPTER_I_LOOKUP.md) · [第II章の早見表](docs/CHAPTER_II_LOOKUP.md) · [第III章の早見表](docs/CHAPTER_III_LOOKUP.md) · [検索用 HTML](docs/search.html) · [検証記録](docs/VERIFICATION.md)

## 尖点のブローアップから多重劣調和関数まで

**v0.61.0（2026-12-19）** では、第III章に **III.2.73–95 の23項目** を追加しました。内訳は Lean検証済み17項目、仮定付き1項目、定義・記法5項目です。[第III章の案内](docs/CHAPTER_III.ja.md)から各項目の仮定と利用例を参照できます。

- **III.2.73–74**　[尖点の解消](Examples/CuspBlowups.lean)では、3回のブローアップで現れる例外因子の重複度 2、3、6 を計算します。[イデアルとその根基の比較](Examples/FatPointBlowups.lean)では、重複度を残すと必要なブローアップの回数が変わります。
- **III.2.75–86**　[多重調和関数の分解](Examples/PluriharmonicObstruction.lean)や、[多重劣調和性と正カレントの関係](Examples/PlurisubharmonicCurrents.lean)を扱います。
- **III.2.87–95**　[正則円板による判定](Examples/Potentials.lean)、[最大値原理](Examples/ComplexMaximumPrinciple.lean)、[複素多様体上の閉多重極集合を越える延長](Examples/PluripolarRemoval.lean)を扱います。

**III.2.88 の仮定**　任意の複素空間で多重劣調和関数を正則円板に引き戻すと劣調和関数になります。上半連続関数について、被約化が滑らかなら逆向きも証明しています。一般の逆向きでは、被約化の特異点で[局所的な多重劣調和延長の芽が存在すること](docs/DISK_CRITERION.ja.md)を仮定します。多重劣調和性を出発点とする III.2.90–91 の最大値原理と定数性には、この仮定は不要です。

[この版の検索用 HTML](https://github.com/takayuki-koike-math/anns-lean/raw/refs/tags/v0.61.0/docs/search.html) · [講義ページの検索](https://tkoike.com/lecture/komaba2026/?lang=ja#lean) · [因子と特異点解消の利用例](Examples/DivisorResolution.lean)

### Lean で宣言を確認する

1件目は被約化が滑らかな場合の円板判定です。2件目は v0.60.0 と同じ import で使える[稠密開集合上の底変換定理](Examples/OkaGeneric.lean)です。

```lean
import ANNS.ChapterIII.HolomorphicDiskCriterion
import Oka.GenericCohomologyTheorem

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_criterion_smooth_reduction
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.generic
```

底が被約で連接層の台上で写像が固有なら、ある稠密開集合上で全高次順像が局所自由になり、そこへの任意の解析的底変換と可換です。[層別化を使う場合](docs/OKA.ja.md)には、まず各層に族を引き戻します。

## 複体の超コホモロジー

**Oka 0.1135.0** · [新しい5件の利用例](Examples/OkaHyper.lean) · [仮定と導入方法](docs/OKA.ja.md#複体の超コホモロジー) · [Oka の主な23件](docs/OKA_INDEX.md)

始域が Hausdorff な複素空間の間の固有正則写像に対し、下に有界な導来圏の対象のコホモロジー層が連接なら、導来順像のコホモロジー層も全次数で連接です。`import Oka.HyperGrauert` でこの定理を使えます。

残る4件は連接層の下に有界な複体を扱い、各項の台上で写像が固有とします。具体的には平坦な底変換、ファイバーの超コホモロジーの次元が跳ぶ集合、有限個の円板による特殊化の判定、射が同型にならない点の集合を扱います。平坦性を課す対象と台の像の局所有限性の要否は定理ごとに異なります。

## 最高次数の底変換と補間

[底変換と補間の利用例](Examples/OkaBaseChange.lean)

連接層 `M` の台上で正則写像 `f` が固有とします。新しい底の像の各点で、ファイバーと台の交わりの次元が `q` 以下なら、第 `q` 次の標準底変換射は同型になります。平坦性や被約性は仮定しません。

```lean
import Oka.TopDegreeUniversal
import Oka.TopDegreeThickInterpolation

#check Oka.Grauert.AnalyticSpace.TopDegree.base_change
#check Oka.Grauert.AnalyticSpace.TopDegree.thick_interpolate
```

二つ目は Stein な底の閉離散集合上で無限小ファイバーの類を補間する定理です。次元の仮定はこの集合の各点で足ります。[検索用 HTML](docs/search.html) で「底変換」「補間」と検索できます。

## コンパクト Riemann 面の三角形分割

コンパクト Hausdorff Riemann 面には有限な位相的三角形分割が存在します。連結性は仮定しません。`lake build ANNS.Riemann.Triangulation` でこの結果に必要な部分だけをビルドできます。

```lean
import ANNS.Riemann.Triangulation

#check ANNS.Riemann.compact_riemann_triangulable
```

[仮定と証明の概略](docs/RIEMANN.ja.md)と[有限三角形分割・有限良被覆の利用例](Examples/RiemannFinite.lean)をご覧ください。[検索用 HTML](docs/search.html) で `compact_riemann_triangulable` を検索すると、番号付き513項目とは別の補足として表示されます。

## 岡–Cartan の定理と連接性定理

**[Oka 0.1135.0 を別のプロジェクトで使う](docs/OKA.ja.md)** · [English](docs/OKA.md) · [定理 A・B の使用例](Examples/OkaCartan.lean) · [Grauert の使用例](Examples/OkaGrauert.lean)

v0.60.0 の3,774モジュールをすべて残し、502本を追加して [Oka の全4,276モジュール](docs/OKA.ja.md)を収録しました。岡–Cartan A・B、岡の三つの連接性定理、アトラスを使った Grauert の定理は `import Oka.GrauertLocalNormalization` から利用できます。局所方程式で与えた複素空間には `import Oka.RingedAnalyticTheorem` が使えます。

**ANNS の複素空間と直像関手**を使う場合は、`lake build ANNS.ChapterIII.ComplexSecondCoherence ANNS.ChapterIII.ProperDirectImage` で次の2本をビルドします。[岡の第二連接定理](Examples/LocalGeometry.lean)と [Grauert の固有直像定理](Examples/SingularAndFinite.lean)はいずれも非被約空間に適用できます。

```lean
import ANNS.ChapterIII.ComplexSecondCoherence
import ANNS.ChapterIII.ProperDirectImage

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169
```

## v0.61.0 の収録範囲

| ANNS v1.2 | Lean検証済み | 仮定付き | 定義・記法 | 合計 |
| --- | ---: | ---: | ---: | ---: |
| [第I章](docs/CHAPTER_I.md) | 230 | 0 | 13 | 243 |
| [第II章 §2・§3 と章末問題](docs/CHAPTER_II_052.md) | 100 | 0 | 27 | 127 |
| [第III章 §1](docs/CHAPTER_III.ja.md) | 41 | 0 | 4 | 45 |
| [第III章 §2 の収録分](docs/CHAPTER_III.ja.md) | 66 | 5 | 27 | 98 |
| **合計** | **437** | **5** | **71** | **513** |

[検索用 HTML](docs/search.html) には、上の513項目、コンパクト Riemann 面の補足1件、Oka の23件を合わせた537件を収録しています。[第III章の補足表](docs/CHAPTER_III_SUPPLEMENT.md)には別途、式51個と本文5か所を載せています。式 `III.2.(164)` から `III.2.(171)` までを探すときは、同じ数字の番号付き項目と区別するために括弧を付けてください。

**Lean検証済み**は、形式化した命題がその仮定のもとで Lean の証明検査を通ったことを示します。**仮定付き**の5件は外部入力を明示しています。III.2.88 の[特異点での局所延長](docs/ASSUMPTIONS.md#singular-disk-criterion)と [III.2.71・72 の局所主化・特異点解消](docs/ASSUMPTIONS.md)に加え、III.2.55 は[実解析的三角形分割](docs/ASSUMPTIONS.md#real-analytic-triangulation)を、III.2.57 と式 (164) は[正則関数の芽に対する解消](docs/ASSUMPTIONS.md#local-principal-resolution)を仮定します。後者は [III.2.71 の主化の仮定から導けます](ANNS/ChapterIII/PrincipalizationGradient.lean)。III.2.56 は分割が与えられた場合を扱います。[実解析的な定理の適用範囲](docs/REAL_ANALYTIC_TOOLS.ja.md)もご覧ください。

「定義・記法」には比較命題を伴う項目もあります。III.1.37 は式 (135) 周辺の数学的内容に限ります。第II章 §1 の Siegel 関係7項目は別プロジェクトで扱います。残りの項目については[今後の予定](docs/ROADMAP.md)を参照してください。原文との対応には別途吟味が必要です。相違にお気づきの際は番号と宣言名をお知らせください。

## 射影直線上で次数の符号を確かめる

[III.2.25（本文 p.415）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=433) では、複素向きを入れた射影直線 ℙ¹ 上で、普遍直線束、その双対、接束の次数が順に −1、1、2 となることを確かめます。

```lean
import ANNS.ChapterIII.ProjectiveDegrees

open ANNS.ChapterIII.ComplexGeometry.LineDegree
open ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric

example : degree (integralC1 taut) = -1 ∧
    degree (integralC1 hyperplane) = 1 ∧ degree (integralC1 tangent) = 2 :=
  ⟨degree_taut, degree_dual, degree_tangent⟩
```

[利用例](Examples/ProjectiveDegrees.lean)では、遷移関数の巻き数と正規化した曲率の積分値の一致や、III.2.26 の商計量の正値性も確認できます。Git と Elan を用意し、リポジトリのルートで次のコマンドを実行します。

```sh
lake exe cache get
lake build ANNS.ChapterIII.ProjectiveDegrees
lake env lean Examples/ProjectiveDegrees.lean
```

## Hartogs の定理を使う

[III.1.18–22](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=371) は、各変数についての正則性、同時正則性、級数表示、Cauchy–Riemann 方程式の関係を扱います。たとえば次の例では、各変数についての正則性から連続性を導きます。

```lean
import ANNS.ChapterIII.SeparateAnalyticity

open ANNS.ChapterIII.Hartogs

example {n : ℕ} {D : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}
    (hD : IsOpen D) (hf : Separate D f) : ContinuousOn f D :=
  (hf.analytic hD).continuousOn
```

局所二乗可積分な弱解に対しては、III.1.19 により、ほとんど至る所で元の関数と一致する正則な代表元が一意に存在します。連続性を仮定すれば、元の関数自身が正則になります。[利用例](Examples/SeparateAnalyticity.lean)と[第III章の案内](docs/CHAPTER_III.ja.md)に詳しい条件があります。

Hartogs の定理の利用例を試すには、次を実行します。

```sh
lake exe cache get
lake build ANNS.ChapterIII.SeparateAnalyticity
lake env lean Examples/SeparateAnalyticity.lean
```

短時間で試すには `lake build ANNS.ChapterIII.PositiveForms` と `lake env lean Examples/PositiveForms.lean` が便利です。[正値形式の利用例](Examples/PositiveForms.lean)には III.1.25 の体積公式も含まれます。

## 第III章で岡の第一連接定理を使う

リポジトリのルートで次を実行すると、岡の第一連接定理に必要なモジュールだけをビルドし、短い利用例を確認できます。Git と Elan を使用します。

```sh
lake exe cache get
lake build ANNS.ChapterIII.OkaFirst
lake env lean Examples/FirstCoherence.lean
```

[定理 III.1.41（本文 p.388）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=406) は、任意の次元の複素数空間の開集合上で、正則関数の構造層が連接であることを述べます。

```lean
import ANNS.ChapterIII.OkaFirst

open TopologicalSpace ANNS.ChapterIII ANNS.ChapterIII.Coherence

example (n : ℕ) (Ω : Opens (Fin n → ℂ)) : CoherentRing (holomorphicSheaf Ω) :=
  theorem_1_41 n Ω
```

[連接性の定義の比較](docs/COHERENCE.ja.md)から、同梱した Oka の定理を ANNS の形で使えます。[Weierstrass の除法と準備定理](docs/LOCAL_ALGEBRA.ja.md)、[球面ノルムと完備化](docs/SELECTED_VARIABLES.ja.md)、[強 Noether 性](Examples/CoherentSheaves.lean)にも利用例があります。

## まず一つの証明を読む

[Mini-Exercise I.9.3（本文 p.201）](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=219) は、複素平面全体で正の調和関数が定数になることを示す問題です。[付録 p.854 の第2解](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=872) は調和共役と Liouville の定理を使います。[Lean の証明](ANNS/ChapterI/PositiveHarmonic.lean) では指数関数を使って有界な整関数を作り、任意の実数を下界にもつ場合まで示します。

```lean
import ANNS.ChapterI.PositiveHarmonic

#check ANNS.OneVariable.mini_exercise_9_3
#check ANNS.OneVariable.harmonic_lower_bound
```

[実際の使用例](Examples/OneSidedLiouville.lean) や、[I.7.37 位相的複素線束の分類](Examples/LineChern.lean)、[I.9.5 Lelong–Poincaré 公式](Examples/LelongPoincare.lean) も参照できます。

## 第II章の定理を使う

[Example II.3.65](Examples/FlatSheafResolutions.lean) では平坦係数の微分形式とカレントによる分解を、[Example II.3.73](Examples/CompactIntegrationFormula.lean) ではコンパクト台付きの比較同型を扱います。後者の代表元についての式は次のように確認できます。

```lean
import ANNS.ChapterII.LocalDRIntegrationClass

#check ANNS.ChapterII.LocalDeRham.Supported.formula73_representative
```

この定理では向き付けられたアトラスとコンパクト集合の増大列を指定します。第I章の I.7.37 では三角形分割可能性を仮定します。利用の際は各宣言の型と[仮定](docs/ASSUMPTIONS.md)を確認してください。収録範囲は番号ごとに定めており、番号のない記述やすべての別証明を網羅するものではありません。

[章末問題 II.Ex.2 の利用例](Examples/RefinedWinding.lean) では、巻数と正則な対数の存在を調べられます。

## 番号・用語から探す

[講義ページ](https://tkoike.com/lecture/komaba2026/?lang=ja#lean)ではブラウザから検索できます。この版の[検索用 HTML](docs/search.html) は GitHub の **Download raw file** から保存して開いてください。初期表示は英語です。「日本語」で表示を切り替えられます。番号、日英の見出し、Lean の宣言名から検索できます。検索はオフラインで動作します。講義ノートや GitHub へのリンクを開くにはインターネット接続が必要です。

Python 3.11 以降では、ビルド前でもプロジェクト直下で次のコマンドを実行できます。

```sh
python3 scripts/lookup.py III.2.68 --lean --match index_two
python3 scripts/lookup.py 'III.2.(171)' --lean --match formula_171_finite
python3 scripts/lookup.py III.2.163 --lean --match theorem_2_163
python3 scripts/lookup.py III.2.169 --lean --match theorem_2_169
python3 scripts/lookup.py III.2.22 --lean --match proposition_2_22
python3 scripts/lookup.py III.2.25 --lean --match degree_tangent
python3 scripts/lookup.py 'III.2.(395)' --lean --match formula_395
python3 scripts/lookup.py III.1.18 --lean --limit 2
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 2
python3 scripts/lookup.py III.1.41 --lean --limit 3
python3 scripts/lookup.py III.1.28 --lean --match division_on_cylinder
python3 scripts/lookup.py I.7.37
python3 scripts/lookup.py I.9.3 --lean
python3 scripts/lookup.py II.3.65 --lean --limit 3
python3 scripts/lookup.py II.3.73 --lean --match formula73_representative
python3 scripts/lookup.py II.Ex.2 --lean --match contour
```

## ビルドと検証

必要な Oka のソースを含むため、別の Oka パッケージや手元の ZIP は不要です。Git、Elan、Python 3.11 以降を用意し、プロジェクト直下で実行します。Lean 4.37.0-rc1 と mathlib の版は固定しています。[別プロジェクトからの利用例](README.md#build-and-reuse)もあります。

```sh
lake exe cache get
python3 scripts/verify.py
```

## 作成経緯

講義ノート ANNS の著者である小池貴之がこのプロジェクトを企画し、数学的な方針を示しました。OpenAI Codex がノートとその参照文献、著者の指示をもとに Lean コードを生成しました。多くの箇所でノート自体が証明方針の指示となり、個々の証明について著者が改めて詳細を指示せずに形式化が進みました。

本版の作成時点で小池はまだ独力で Lean コードを読めないため、形式化した命題や証明、検証結果については Codex の説明を通じて把握しています。

## 引用とライセンス

Takayuki Koike, *ANNS Lean*, v0.61.0 (2026). 引用時にはコミットIDと宣言の完全修飾名を、番号付きの項目には ANNS v1.2 の番号も併記してください。[引用情報](CITATION.cff)

Copyright © 2026 Takayuki Koike. ソフトウェアには [Apache License 2.0](LICENSE) を適用します。[第三者の著作物に関する表示](docs/THIRD_PARTY_NOTICES.md)もご覧ください。講義ノートや参考文献の PDF は適用対象外です。
