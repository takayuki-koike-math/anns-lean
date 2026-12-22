# III.2.113　特異計量での Hörmander 評価

ANNS v1.2 pp.464–468、式 (187)。[正則化込みの定理](METRIC_SMOOTH_APPROXIMATION.ja.md) は `import ANNS.ChapterIII.MetricSmoothApproximation` にある。`ANNS.ChapterIII.MetricRegularization.estimate_187` が原文のデータから解と評価を返す。

以下は正則化を分けた中間定理 `import ANNS.ChapterIII.SingularHormander` の説明である。
[利用例](../Examples/SingularHormander.lean) と [依存検査](../Verification/SingularHormanderAudit.lean)。
主な名前空間は `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge`。

## 主張と入力

`theorem_2_113` は複素次元 n の Kähler 多様体、滑らかな多重劣調和な尽きる関数、正の連続関数 ε、正則直線束上の特異計量 s に対する定理である。通常の Hausdorff、σ コンパクト、Borel の設定で、本文の正次数を Lean では q + 1 と書く。上限 q + 1 ≤ n は使わない。結論 `Solves187` は可測な係数を持つ解 f、弱方程式 ∂̄f = w、特異計量での二乗可積分性と次の評価をまとめたもの。

`∫ |f|² dV ≤ ∫ |w|² / ((q + 1) ε) dV`

[De1, Theorem 9.1, pp.504–505] の必要な場合を `RegularizationInput` として分離し、`MetricRegularization.regularization_input` で証明した。これを使う箇所は `theorem_2_113` と `equation_187` の冒頭。滑らかな計量 aᵢ が s に単調増加し、iΘ(aᵢ) ≥ (ε − δᵢ)ω、0 ≤ δᵢ ≤ M、δᵢ → 0 a.e. となることを使う。δᵢ と M は連続。一様収束は仮定しない。正則化列を与える場合は `solve_measured`、s が滑らかな計量と a.e. 一致する場合は `theorem_2_113_smooth` でこの入力は不要。[De1, Theorem 5.1] の可解性や評価自体は前提にしていない。

## カレントとの対応

| 宣言 | 読み方 |
|---|---|
| `SingularLower`、`lower_current_criterion` | 全局所枠で非負テストと任意の複素方向を使い曲率下界を定義。正次元のチャートでは重みの Hessian カレントと εω の差の半正値性に同値 |
| `smooth_lower_iff` | 滑らかな計量では Chern 曲率行列による全チャートの不等式に同値 |
| `represents_iff_coefficients` | 任意階数。L² 完備化の点ごとの代表と、座標係数が Lebesgue 可測で二乗ノルムが可積分な切断の対応 |
| `equation_187`、`RegularCoefficients.apply` | 可測性と積分条件から、入力と解の係数の局所 L² 性、局所 L¹ 性と分布への作用を得る。テスト可能性を別に要求しない |
| `weakDerivative_iff`、`weaklyClosed_iff` | カレントの弱方程式を滑らかなコンパクト台テストと形式随伴で定義し、III.2.107 の最大閉作用素のグラフと照合 |
| `transferField_mass`、`transferField_weak` | 補助の滑らかな直線束計量 h の取り替えで特異ノルムと弱方程式が不変 |

ここでは可測係数をもつカレントを扱う。各点の値はテスト切断を点評価の核で割ったファイバーに取り、座標係数は `fieldCoeff` で読む。係数分布は `coeffDistribution`。任意の分布係数からの局所可解性は III.2.114 の別の問題である。

## 評価の証明

1. `Fundamental.Metric.complete_of_exhaustion` は φ を定数だけ動かして 1 以上とし、ω に i∂∂̄(φ²) を加える。曲線長による φ の変動評価から Cauchy 列がコンパクト集合内に留まることを示す。
2. `compensated_cauchy` は (185)–(186) を用いて正則化による曲率の不足を (q + 1)δᵢ で補う。III.2.106 と同時グラフ近似を `localized_graph_bound` で使う。
3. `projection_error` で閉核への直交射影のエネルギー減少量と固定した一項に対する優収束を使う。`CommonEstimate.remove_defect` で局所化後の誤差を除き、`remove_cutoff` でカットオフを外す。
4. `solve_regularized` は III.2.111 の完備計量による近似を使って元の底計量の評価を得る。`increasing_solution` は各 aᵢ の最小解を a₀ に移して強収束させ、各段階の閉球への持ち上げと極限積分から s の評価を得る。

本文の q = 1 の部分レベル集合ごとの構成を、全正次数で同じ底計量上の正則化列を使える形に変更している。
