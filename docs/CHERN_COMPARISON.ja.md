# 第一 Chern 類と曲率の比較

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 の命題 III.2.22（pp.413–414）を使うには `ANNS.ChapterIII.ChernComparison` を import する。[利用例](../Examples/ChernComparison.lean) と [原文番号の索引](CHAPTER_III_LOOKUP.md) がある。

## 使い方

`X : TopCat.{0}` に Hausdorff 性とパラコンパクト性を仮定し、`A : Atlas X`、`L : HolBundle.Object A 1`、`h : L.data.Metric` とする。`A` は複素チャートのアトラスである。証明には可算性を必要としない。

```lean
import ANNS.ChapterIII.ChernComparison

open ANNS.ChapterIII.ComplexGeometry

variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X] {A : Atlas X}
    (L : HolBundle.Object A 1) (h : L.data.Metric)

example : L.data.deRhamTwo (h.realClass ⊤) = L.data.realC1 :=
  h.proposition_2_22
```

- `h.chernReal ⊤` は局所的に `(i / (2π)) • Θₕ` で与えられる実二形式である。`h.chernCocycle ⊤` が閉性を含み、`h.realClass ⊤` は大域的な完全形式で割った商での類を表す。
- `L.data.c1` は II.3.86 の指数完全列で定義した整数係数の類である。`realC1` は整数から実数への係数写像を適用する。
- `h.realC1_representative` は比較同型を逆方向に使う。`h.mini_2_21` は実 de Rham 商の中で計量独立性を与える。
- `L.data.pullObject hf` の点 `y` でのファイバーは `L.V (f y)` である。`h.proposition_2_22_natural hf g` は引き戻し束上の任意の滑らかな Hermite 計量 `g` に適用できる。`h.pull_exact hf g` は正規化した曲率の差に対して大域的な一形式の存在を与える。

## 比較同型の構成

`RealForms` は全チャートで実性、全次数、座標変換則を満たす形式の空間である。零形式と局所定数の関係を `constant_exact` で確認する。`Radial.formula` は星形領域上の正次数で積分によるホモトピー公式を証明する。mathlib の `CliffordAlgebra.contractLeft`、パラメータ付き区間積分と微積分の基本定理を使う。`locally_exact` は各点で凸な座標近傍に制限し、共役との平均で実の原始形式を取る。

実微分形式の層の正次数コホモロジーの消滅は `real_acyclic` で示す。開被覆に従属する滑らかな重みを構成し、局所有限和で順序付き Čech コサイクルを解き、II.3.79 を使って層コホモロジーに移す。この消滅と二つの短完全列で得た加法群同型が `deRhamTwo` である。

## 原文の符号と被覆

`eₖ = gⱼₖ eⱼ`、`gⱼₖ = exp(2πi fⱼₖ)` とする。II.3.79(iii) の `refine_lift` を II.3.86 の指数写像に適用して一つの細分上で連続な対数を取り、正則性を `LogCover.holomorphic` で証明する。良い被覆や三角形分割の存在をこの命題の仮定に加える必要はない。

局所重みを φⱼ として βⱼ = dᶜφⱼ とおく。F = (i/2π)Θₕ に対して dβⱼ = F、βⱼ − βₖ = d Re fⱼₖ、δ Re f = n が成立する。したがって Appendix A.1.5（p.779）の b は −β である。`cech_deRham_two` が二つの境界写像の合成に負号を付け、`LogCover.comparison` が整数二コサイクルの実像を復元する。

## 自然性の確認

`pullReal` は正則写像のチャート表示のヤコビ行列から直接定める。`pullReal_d` が外微分との可換性を与える。`pullDR` はその商写像であり、`deRhamTwo_natural` は任意の実二次の類について II.3 の導来引き戻しと比較する。遷移関数側には I.7.26 の共通細分での比較と `ANNS.ChapterII.ContinuousAtlas.pull_chern` を使う。

[公理・依存検査](../Verification/ChernComparisonAudit.lean) に主定理、局所完全性、消滅、二つの自然性の経路を収録した。
