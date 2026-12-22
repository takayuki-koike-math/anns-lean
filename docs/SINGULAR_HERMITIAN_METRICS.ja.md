# III.2.112　特異 Hermite 計量

ANNS v1.2 p.464。入口は `import ANNS.ChapterIII.SingularHermitianMetrics`。
[利用例](../Examples/SingularHermitianMetrics.lean) と [依存検査](../Verification/SingularHermitianMetricsAudit.lean)。

`ComplexGeometry.HolBundle.Presentation` の直線束 L に対し、`L.SingularMetric` は滑らかな基準計量と実数値の局所可積分補正 ψ の組。補正の a.e. 代表を一つ取っている。各座標域での a.e. 同値で割った型が `SingularMetric.AlmostEverywhere L` である。

## 計量と曲率

| 宣言 | 内容 |
|---|---|
| `definition_2_112`、`form_class` | 重みの a.e. 同値と実際のファイバー上の Hermite 形式の a.e. 一致が同値 |
| `rebase_form`、`reference_shift` | 基準計量の取り替えと補正の滑らかな差 |
| `frame_sq`、`weight_change` | 局所枠での長さの二乗 exp(−ϕⱼ) と遷移式 |
| `background_form`、`curvature_formula` | 各表示で iΘₕ = iΘ∞ + i∂∂̄ψ。滑らかな部分は (149) と一致し、テスト関数での部分積分により正則カレントと同一視 |
| `localCurvature_change` | 任意の二つの枠と重なりで、(124)–(125) の座標変換によってカレントが一致 |
| `semipositive_iff`、`psh_transition` | III.2.82 の積分判定を使い、半正のとき多重劣調和代表を取る。重なり上の等式は値が −∞ の点も含む |
| `globalCurvature`、`Equivalent.global_eq` | 半正のとき III.2.100 の大域的な閉正カレントを与える。a.e. 同値な計量から同じ大域カレントを得る |

`regularization` は座標域内に閉球が収まれば、任意の小さい同心球で畳み込みの単調減少、下限の点ごとの一致、指数重みの単調増加と a.e. 収束を与える。`constant_lower` は Hermite 行列による下界を方向ごとの試験不等式から滑らかな行列不等式に移す。ここでの正則化は各枠内に限る。異なる枠での畳み込みの貼り合わせは仮定していない。

## 積分の表記

`Hodge.bundleWeight` は滑らかな任意の補助計量に対する倍率。`Hodge.weightedPair` と `Hodge.weightedSquare` は指定された集合上の積分で、`pairClass`、`squareClass` は a.e. 同値類上で定義される。`weighted_top_pair` と `weighted_top_square` は可測集合で (n,0) の積分が底計量の選択によらないことを (185) の等号と偏極から示す。積分の存在を別に検査するときは mathlib の `IntegrableOn` を用いる。
