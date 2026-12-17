# 複素微分形式と正規座標

ANNS v1.2 の III.1 pp.332–342 と Remark III.1.25（p.376）を扱います。入口は `import ANNS.ChapterIII.PositiveForms` です。[短い利用例](../Examples/PositiveForms.lean) と [依存検査](../Verification/PositiveFormsAudit.lean) があります。

## 原文の記号から探す

| 原文 | 主な宣言（`ANNS.ChapterIII.` 以下） | 内容 |
|---|---|---|
| (91)–(92) | `ComplexTangent.formula_91`、`remark_1_1` | 複素化と実接空間からの写像 |
| (93) | `Bidegree.coefficientEquiv`、`formula_93` | 狭義増加添字での係数と形式の相互変換 |
| (94) | `Bidegree.formula_94_real` | 外積代数の共役による実性と行列の Hermite 性 |
| (95) | `Bidegree.realize11_ppForm`、`OneOne.formula_95` | 実ベクトルへの評価と I.8 の連続交代形式 |
| III.1.5 | `Bidegree.definition_1_5_regular` | 半正値の滑らかな形式と、それが与えるカレント |
| III.1.6 | `Bidegree.remark_1_6_one`、`remark_1_6_top` | 両端次数での強半正値性と弱半正値性 |
| III.1.7 | `Bidegree.lemma_1_7_coordinates`、`lemma_1_7_iii` | 外積、引き戻し、正半定値行列による判定 |
| (96)–(98) | `NormalCoordinates.formula_96`、`OneOne.formula_97`、`NormalCoordinates.lemma_1_9_pullback` | ユニタリ対角化、定数項の正規化、対称な二次補正 |
| (99) | `Bidegree.mini_exercise_1_10` | 滑らかな形式・テスト形式・カレントでの二つの微分の二乗 |
| (129) | `NormalCoordinates.remark_1_25`、`Bidegree.remark_1_25_on` | 双正則座標と体積公式 |

## 三つの表示の使い分け

`ComplexTangent.H n` は `Fin n → ℂ` です。実ベクトルとして使うときはスカラーを制限します。実部・虚部を並べて複素化したものが `TC n` です。`to10` の像は v − iJv で、偏微分の基底 `partialZ` には 1/2 を掛けます。この係数が Mini-Exercise III.1.4 の 2 に反映されます。Hermite 形式 `OneOne.h` の第一変数は線形です。

`Bidegree.Alg n` は dz の n 文字、続いて共役側の n 文字を持つ mathlib の外積代数です。`Bidegree.Field M n` は M を係数とする外積テンソルで、`forms M n p q` が双次数部分です。`total_decomposition` と `forms_independent` は全次数での直和を表します。増加添字は `Positivity.Index p n` です。`ppForm R a` には重複した行の表示も許し、係数の一意性を使うときは `R := Positivity.selector` とします。`StrongAt` は分解可能な正の項の有限非負結合です。III.1.6 は形式の p = 1 と p = n の同値に加え、[特異なカレントを含む同値](ENDPOINT_CURRENTS.ja.md) も示しました。

外微分の計算では `NormalCoordinates.form a x` が I.8 の外積で構成した実接空間上の複素数値連続交代形式です。係数を (95) で与えた外積テンソルとの照合が `realize11_ppForm`、引き戻しと実 Fréchet 微分との照合が `form_pull` です。III.1.9 の消滅条件は mathlib の `extDeriv` で、他に閉性を仮定しません。`Formula98` では局所座標の絶対値二乗和に対する大 O を使います。

## テスト関数とカレント

`Ω : TopologicalSpace.Opens (H n)` に対し `Bidegree.Scalar Ω` は Ω 上で滑らかな関数を外側で零とした代表元です。`ofSmooth` で与えた関数を取り込めます。境界での正則性は仮定しません。`Test Ω` は mathlib の `TestFunction Ω ℂ ⊤` で、`Current Ω` はその複素強双対です。I.6.49(ii) の `ANNS.Distribution.extend` を負の方向微分に適用し、Wirtinger 微分を係数ごとに定義しました。`transposed` が符号の検算です。

`SemipositiveCurrent` は Ω 上の滑らかな可変試験形式に対して、外積が Ω 内で局所有限な正測度になるという条件です。局所有限性は定数 1 の局所可積分性で表し、積分には周囲の空間上の測度を使います。Ω 外でテスト関数が零なので、外側での測度の値は影響しません。実係数条件 `HermitianCurrent` は独立に記述しました。

`regularCurrent_iff` の基準測度は局所有限かつ空でない開集合に正の測度を与えるものです。順方向では mathlib の `exists_contDiff_tsupport_subset` により点ごとの符号を取り出し、逆方向では `withDensity` によって測度を構成します。`regularCurrent_one` で (1,1) の行列判定に直結します。

## Appendix との対応

- III.1.2（p.890）は共役と交代積が交換することを証明し、`integral_conj` を使います。任意の実フレーム・積分測度に対して成り立つため、試験形式にも制限できます。
- III.1.4（pp.890–892）は実計量の三種類の成分と g(u,v) = ω(u,Jv) を得ます。III.1.25 では実計量のグラム行列を作り、複素化した行列の行列式から体積密度を求めます。向きには各座標の実軸と虚軸を交互に並べます。外積の n 乗に現れる階乗も、可換な二次形式の各項の二乗が零であることから計算します。
- III.1.10（pp.892–893）は係数の混合偏微分の交換と外積の反交換を組み合わせます。両微分の混合項の和も零になります。

この範囲に新たな外部仮定はありません。使用する数学的な仮定は各宣言の引数に表れます。
