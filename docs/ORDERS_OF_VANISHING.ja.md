# III.2.61–62　点と超曲面に沿う消滅次数

ANNS v1.2 pp.434–435。入口は `import ANNS.ChapterIII.OrdersOfVanishing`。
[利用例](../Examples/OrdersOfVanishing.lean) と [依存検査](../Verification/OrdersOfVanishingAudit.lean) を併記した。
以下では `ANNS.ChapterIII` を省略する。値域は零の芽にも使える ℕ∞ とした。

## III.2.61　点での次数

- `VanishingOrder.order I f` は f が I の r 乗に入る r の上限、`pointOrder` は極大イデアルの場合。`pointOrder_equiv` は局所環同型による不変性を与える。`pointOrder_top` は多様体の茎で値が無限大となる条件を Krull の共通部分定理から示す。
- `definition_2_61 e hP he` は任意の中心付き座標と芽を表す任意の Taylor 級数に対する比較。`chart_series` は実際のチャートからその級数を取り、`minimum_degree` は零でないとき最小全次数を与える多重指数を返す。`mem_iff_coefficients` は全次数 r 未満の係数の消滅判定である。
- 座標による極大イデアルの生成には III.1 の `Weierstrass.maximal_eq_coordinates` と Oka の Hadamard 補題を再利用した。冪の次数ごとに斉次代表を取り、直線制限でその消滅を判定する。各次数の対角値と多重指数係数の変換は III.1.18 の `Hardy.block_coefficients` と mathlib の多変数多項式で行う。
- `disc_order` は一変数での `analyticOrderAt` との一致。`common_line` で二つの芽の点次数を同時に実現する直線を取り、`pointOrder_mul` で積の公式を示した。

## III.2.62　既約超曲面に沿う次数

`ComplexGeometry.AnalyticGeometry.Along` で、原文の開集合を一つの多様体 R として扱う。`ord R A f` が大域切断 f の A に沿う次数。`Family` は点ごとの単元倍を許す局所方程式の族で、`Family.ofSection` が通常の切断をこの枠に入れる。`exponent` は各点の消滅イデアルの冪による次数の下限である。

1. `definition_2_62` は任意の点で被約局所方程式の重複度と一致することを示す。`branch_order` は特異点で局所枝が複数ある場合にも一つ一つの枝で一致することを示す。`section_exponent` は近傍上で f = tᵐg と書け、超曲面上で g が恒等的に 0 ではないという原文の条件そのもの。`ord_top` は連結な場合の無限大の判定。`ord_mul` は積の公式。
2. 証明では m 回割れる段階で、消滅イデアルの m 乗と f の生成イデアルが一致しない点を `exceptional` と定めた。局所表示は残余因子 g の零点である。m が有限の最大値なら III.2.45 の恒等定理によりその補集合は A で稠密。`cancel_dense` と `Represents.coprime` により、残余因子が個々の点で 0 になっても、どの枝の素元も残余因子を割らない。
3. `smooth_order` では正則点で被約方程式が極大イデアルの二乗に入ると、中山の補題と次元評価に矛盾することを示す。`general_point`、`exists_transverse`、`transverse_line` は例外集合を除いた正則点での点次数と横断円板の比較を与える。
4. `chart_exponent` は実際の開埋め込みと、座標超平面であるという局所的な点集合の記述から使える。`coordinate_min` は最小指数の存在を示す。`VanishingOrder.first_jet` では横断変数の微分が超平面上で初めて恒等的に消えなくなる次数とも照合した。座標での除法には `Oka.Cartan.slope_hol` を利用。`VanishingOrder.example_2_62` は z²w³ の点次数 5 と各座標超平面での次数 2、3 を計算する。

追加の外部仮定はない。
