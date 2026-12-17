# Riemann 面の接束計量と曲率

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 pp.414–415、III.2.23・24 と式 (151)–(153) を使うには `ANNS.ChapterIII.SurfaceMetrics` を import する。[利用例](../Examples/SurfaceMetrics.lean) に、座標値を与えて各結果を取り出す方法がある。

## 三つの計量

以下では `ANNS.ChapterIII.ComplexGeometry` を開く。曲率を表す `curvatureAt` は iΘ、`ProjectiveMetric.chern` は (i/2π)Θ の座標表示である。

| 底空間 | 接束計量 | a = ∣∂/∂z∣² | iΘ と基本形式の比 |
|---|---|---|---|
| 射影直線 | `ProjectiveMetric.fs` | 1/(2π(1+∣z∣²)²) | 4π |
| 複素平面 | `Tangent.euclidean` | 1/2 | 0 |
| 単位円板 | `Tangent.poincare` | 2/(1−∣z∣²)² | −1 |

- `HolBundle.Presentation.Metric.NormData.metric` は被覆上で長さの二乗を与える関数から大域的な計量を構成する。同じデータを与える計量の一意性は `NormData.unique`。
- `Tangent.curve_basis` は用いたフレームを接空間の座標微分で特徴づける。`Tangent.RadialCover.real_metric` は g = 2a(dx²+dy²)、`Tangent.RadialCover.curvature_eq` は式 (151) を複素 Hessian の計算に結び付ける。
- `Tangent.VariableRatio.remark_2_24_nonconstant` は a = exp(−1−∣z∣²) の例で、どの複素定数倍も iΘ に一致しないことを示す。

## 射影直線の積分

`ProjectiveMetric.patch 1` が z = Z⁰/Z¹、`patch 0` が w = Z¹/Z⁰ である。`axis_chart` は標準アトラスが座標軸でこのチャートを選ぶことを示す。`tangent_change` は −z² を微分から計算し、`eq_ddc` は両方のチャートで基本形式を ddᶜ log(1+∣z∣²) と同定する。

`integral` は射影直線専用で、複素向きの実二形式の係数を z 平面全体で積分する。III.1.25 の向きに対し i dz∧d z̄ は 2 dx∧dy である。`omitted` と `missed_null` は無限遠一点を除く操作を、`inversion_integral` は反転の実ヤコビアン ∣z∣⁻⁴ を検証する。`integral_eq` により `Consistent` を満たす係数なら w 平面でも積分値は等しい。対象となる二形式では `area_integrable`、`compatible_omega`、`compatible_chern` がそれぞれ可積分性と変換則を与える。

`example_2_23_i` は `integral omega = 1` と `integral chern = 2` を含む。ここで `chern` は III.2.21 の実閉形式 `fs.chernReal ⊤` の評価である。整数係数の第一 Chern 類の符号は III.2.25 に属する。

[公理と依存経路の検査](../Verification/SurfaceMetricsAudit.lean) · [第一 Chern 類との比較](CHERN_COMPARISON.ja.md) · [番号索引](CHAPTER_III_LOOKUP.md)
