# III.2.101　二つの座標軸の積

`import ANNS.ChapterIII.CoordinateIntersection`。
`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes` を開く。

`example_2_101` は ANNS v1.2 p.456 の等式を両順序で与える。
`product_iff` は III.2.100 に従う積であることと、原点での積分カレント `point` に等しいことの同値。
`pointMass` は `Measure.dirac 0`、`support` は台の等式、`compact` はそのコンパクト性、`mass` は全質量 1 である。

## 添字と体積

- `divisorCurrent i` は第 i 座標が消える軸。本文の A は i = 0、B は i = 1。
- `embed j` は第 j 座標を動かす。従って i ≠ j のとき、その像は第 i 座標が消える軸である。
  `axis j` はこのパラメータで試験形式を実際に積分する。
- `lelong_poincare` は `divisorCurrent i = coefficients (axis j)` を示す。
  III.1 の複素体積の係数 1 は実体積の 2ⁿ 倍に当たる。III.2.99 の `Matches` と同じ規約で、`coefficients_action` が両者を換算する。
  `normal_entry` は法線方向の二階微分が通常の座標面積の π 倍になることを示す。
  `off_normal` は接方向の微分を含む全ての成分を消す。
- `global_formula` は III.2.64 の単一の素因子に III.2.99 の `of_smooth` を適用した、環付き空間上の定式化。
  こちらでは零因子の構成から III.2.45 を通じて固定 Oka の証明済みの定理を使う。解消を仮定しない。

## 積の一意性と値

`ProperParam.IsProduct` の第 1・第 2 引数は係数、第 3 引数は試験形式に作用する積分カレントである。
`IsProduct.unique` は III.2.100 の引き戻しの一意性を使う。
`IsProduct.local_wedge` はどのポテンシャルで計算しても、コンパクト集合内での制限が III.2.100 の `Family.wedge` になることを与える。

`pull_potential` は原点を含む直線全体での局所可積分性を含む。
`weightedAxis i` は動く座標の対数を重みとして実際に積分する。
`product i` はこの重み付きカレントの ddᶜ。`isProduct` で上の積と照合する。
`action_product` は試験関数に対する作用で、I.9 の公式 (58) を用いて原点の値に帰着する。
`coefficient_product` と `intersection` はこれを最高次の外積テンソル全体の等式に戻す。
この計算では特異点解消、特異空間の円板判定、Oka の定理 B を使わない。