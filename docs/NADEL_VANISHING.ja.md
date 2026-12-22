# III.2.135　Nadel の消滅定理

ANNS v1.2 p.483 の定理です。特異計量にそのまま適用するには [正則化込みの定理](METRIC_SMOOTH_APPROXIMATION.ja.md) の `ANNS.ChapterIII.MetricRegularization.nadel` を使います。

以下は中間定理の使い方です。`ANNS.ChapterIII.NadelTheorem` を import し、`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge` を開きます。[利用例](../Examples/NadelTheorem.lean) では三つの入口を検査しています。

| 手元の仮定 | 宣言 | 正則化の扱い |
| --- | --- | --- |
| 特異計量と正の曲率下限 | `theorem_2_135` | III.2.113 と共通の `RegularizationInput` |
| 滑らかな計量とほとんど至る所で同値 | `theorem_2_135_smooth` | 定数列から構成 |
| 共通の正の曲率下限をもつ滑らかな計量の増加近似 | `theorem_2_135_monotone` | 誤差を 0 とし、極限での曲率下限も導出 |

`Cartan.PositiveVanishing` は II.3.61 の導来切断が全正次数で零対象となることを表します。定理の対象は `(Modules.tensor (s.multiplier g).asModule).obj (Tangent.omegaWith b n L)` です。`Tangent.omegaTensor` が正則最高次形式の層と直線束の切断のテンソル積を `omegaWith` に同定します。複素次元は 0 も許します。

## 正則化を使う箇所

[De1, Thm. 9.1] の必要部分を III.2.113 と共通の引数に置き、`MetricRegularization.regularization_input` でこの引数を構成します。適用先は元の計量一つです。大域では `Nadel.damp_regularizes` が同じ誤差を保って増加近似を移し、局所では `Nadel.small_solvable` が正則化を作るため、補正した計量や各座標球で別途の入力を要求しません。`#print axioms` は定理の引数を数えないので、この区別は型でも確認してください。

## 証明の対応

1. `Nadel.graphSpace` はカレントとその ∂̄ の両方が各点の近傍で重み付き L² の代表をもつという条件です。`weighted_iff_framed` で座標の有限個の係数に帰着します。`graph_glues` が層条件、`field_product` と `graph_smooth` が積の微分公式と滑らかな関数倍への閉性、`fine` が細性を与えます。
2. 次数ゼロでは `hol_onto` で分布的に閉じたカレントを正則形式に戻し、`readBasis` で局所基底を構成します。`hol_framed` が III.2.133 の乗数イデアルへの所属を判定します。II.3.105 の平坦性、層化前のテンソル積の局所代表、単射に沿った貼り合わせにより `weighted_contract` と `weighted_lift` を得ます。`kernelIso` はテンソル積の加法群の層から核への自然同型です。
3. 正次数の局所完全性 `local_exact` では座標の二乗和を加え、III.2.134 で使った畳み込みから小球上の正の下限をもつ近似を作ります。`solve_chart` が小球で解き、`fits_shift` で補正を外します。
4. 大域では I.4.11(i) の凸関数を `Multiplier.Growth.both` で二つの積分に同時に適用します。`twist_ideal` は滑らかな補正によるイデアルの不変性です。`graph_iff` が弱微分とカレントの微分を照合し、`weighted_top` が可算被覆上で代表を貼り合わせます。`solve_local_mass` から `global_exact` を得て、細層による解消と II.3.66 の加法群への比較で消滅を導きます。

`python3 scripts/lookup.py 2.135 --axioms` で全宣言と公理検査用の Lean コードを取得できます。
