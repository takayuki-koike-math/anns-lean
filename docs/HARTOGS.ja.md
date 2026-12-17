# 各変数の正則性から弱解まで

[III.1.18〜23](CHAPTER_III_LOOKUP.md) の入力、[Lean の利用例](../Examples/SeparateAnalyticity.lean)、[公理と証明の依存検査](../Verification/SeparateAnalyticityAudit.lean) をまとめました。次の形で、任意次元の開集合上の関数に適用できます。

```lean
import ANNS.ChapterIII.HartogsWeak

open ANNS.ChapterIII

example {n : ℕ} {D : Set (Fin n → ℂ)} (hD : IsOpen D)
    {f : (Fin n → ℂ) → ℂ} (hf : Hartogs.Separate D f) :
    ANNS.ChapterIII.PowerSeries.UniformSeries D f :=
  (theorem_1_18 hD).1.mp hf
```

## 原文との照合

| ANNS v1.2 | Lean の条件 | 入力と結論 |
|---|---|---|
| III.1.18(i), III.1.20 | `Hartogs.Separate D f` | 各点 x と各座標 j で、t ↦ f(x + t eⱼ) が t = 0 で複素微分可能。連続性や可測性の事前の仮定は不要。 |
| III.1.18(ii) | `PowerSeries.UniformSeries D f` | 各点のまわりで一つの開近傍と係数を選び、全次数が N 以下の有限和がその近傍上で一様収束する。 |
| III.1.18(iii) | `CauchyRiemann.SmoothSolution` | 実 C∞ で、各 j に対し (∂xⱼ + i ∂yⱼ) f / 2 が零。 |
| III.1.18(iv), III.1.19 | `CauchyRiemann.WeakSolution` | 局所 L² かつ、コンパクト台を持つ滑らかな試験関数に対する ∂̄ 方程式。 |
| III.1.21 | `Hartogs.mini_exercise_1_21` | (108) の一様有界性と各変数の仮定だけで各係数の正則性を得る。 |
| III.1.22 | `Hartogs.Separate.analytic` | 任意の有限次元で同時正則性を得る。n = 0 では座標空間の点が一つであることを使う。 |
| III.1.23 | `PowerSeries.remark_1_23_separate` | 多重円板全体で同じ係数が使える。絶対収束し、任意の有限部分集合をたどる部分和は局所一様に収束する。 |
| 式 (112) | `PowerSeries.formula_112` | [指定変数の球面ノルム](SELECTED_VARIABLES.ja.md) の設定で係数がパラメータについて正則。開球上で多重級数が展開を与え、閉球上でも次数ごとにまとめた和が元の関数になる。 |

I.8 の弱微分と測度には `EuclideanSpace ℂ (Fin n)` を使います。座標の取り出し `CauchyRiemann.coords n` は複素連続線形同値です。条件 (iii), (iv) はこれで引き戻し、原文と同じ (i), (ii) を通常の座標で書けます。

`remark_1_19` の結論では、与えられた関数と正則代表元が開集合上でほとんど至る所一致し、正則代表元同士は開集合の全点で一致します。与えた代表元の連続性が分かる場合は `theorem_1_18_continuous` が直接適用できます。

## 既存の証明と追加した部分

* [HartogsCoefficient](../ANNS/ChapterIII/HartogsCoefficient.lean) は各一変数スライスを単位円板に移し、Oka 0.64.0 の `Oka.Grauert.Cut.taylor`、`taylor_sum`、`taylor_bound` を使います。開円板の半径まで極限を取って式 (109) を得ます。
* [差商](../ANNS/ChapterIII/HartogsDifference.lean) と [強い帰納法](../ANNS/ChapterIII/HartogsInduction.lean) は Appendix の III.1.21 の解答に従います。残りの等比級数を一様に評価し、`Oka.Preparation.holomorphic_locally_uniform_limit_fderiv` を適用します。
* [局所有界性](../ANNS/ChapterIII/HartogsLocalBound.lean) は Baire の定理で一つの小さな有界領域を得た後、方向ごとの一変数問題に帰着します。各次数で悪い方向を選べると仮定すると、I.9.7(ii) をその方向列に適用して矛盾します。このため III.1.22 の高次元化も I.9 の一変数の評価だけで足ります。
* [多重級数](../ANNS/ChapterIII/PolydiscSeries.lean) は同次項ごとに回転の二点平均を繰り返して一つの単項式を取り出し、各半径について幾何級数で抑えます。式 (112) のパラメータ依存性には `Oka.Cauchy.Families.lift` と `Oka.Cauchy.circleFunctional_eq` を使った `Hardy.analytic_coefficients` を再利用します。
* [弱解](../ANNS/ChapterIII/WeakDbarTest.lean) は I.8.37、局所的な積の微分、mathlib の部分積分と試験関数による一意性を使います。滑らかな場合に弱微分が古典微分と一致することを証明し、座標直線の Cauchy–Riemann 方程式と照合します。
* [III.1.41](../ANNS/ChapterIII/HartogsRelations.lean) は `theorem_1_41_separate` と `theorem_1_41_weak` から使えます。後者ではまず III.1.19 の正則代表元を選び、その芽の関係を生成します。零集合上で代表元を変更しても関係の計算は変わりません。

v0.52.0 から使える一変数版などの宣言は `ANNS.ChapterIII.Holomorphic` に残しています。ここでの一般次元版の入口は `ANNS.ChapterIII.HartogsWeak` です。
