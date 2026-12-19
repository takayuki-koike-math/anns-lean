# III.2.102、式 (174)　Lelong 数

`import ANNS.ChapterIII.LelongNumbers` で使える。ANNS v1.2 pp.456–457。
主な名前空間は `ANNS.ChapterIII.Plurisubharmonic.LelongNumber`、
`ComplexGeometry.Atlas` と `ComplexGeometry.AnalyticGeometry.Integration.Lelong`。

- `Atlas.definition_2_102` は正の純次元、点を含む連結成分で恒等的に −∞ ではないという原文の仮定で使う。
  他の成分では恒等的に −∞ でもよい。任意の許容チャートで `formula_174` の上限に一致し、しかも最大値になる。
  `Rate` は穿孔近傍で一様に上から定数を足した対数極と比較する。中心の値をこの不等式に代入しない。
- `Valid.finite`、`Valid.attained`、`Valid.interval` は係数の有界性、上限の達成、係数全体の閉区間表示。
  原点を通る複素直線上で少し小さい対数極を引き、中心で −∞ に延長して I.9 の比較原理を使う。
  `Window.bound` は半径と関数の上界を固定した評価である。これを用い、有限値をとる近傍の一点から係数の上界を得る。
  上限に移り、中心を動かして上半連続性も示す。
- `lelong_chart`、`lelong_bounded` は座標変換と有界な差に対する不変性。後者では二つの片側不等式を用いるので同時に −∞ でも引き算は不要。
  `PotentialCurrent.HasAt.invariant` は一点の近傍でのカレントの一致だけから III.2.100 により多重調和な差に帰着する。
- 局所表示 T = i∂∂̄v に対し `HasAt.lelong_eq` は ν(T,x) = 2πν(v,x) を与える。
  `PotentialCurrent.lelong_ddc` と `Atlas.Potential.number_ddc` はそれぞれ座標と多様体で ν(ddᶜu,x) = ν(u,x)。
  `Atlas.Potential.currentNumber` は III.2.100 の局所表示の同値類に対して定義する。III.2.118 は使わない。
  `level_closed` と `level_nowhere_dense` は III.2.103 の上位集合の閉性と疎性を Siu の定理から独立に与える。
- `number_order` は Taylor 多項式の消滅と適切な直線上の下界から、非零正則関数芽で ν(log |f|²,x) = ordₓ(f) を示す。
  `stalk_number` は層の局所切断、`principal_number` は大域切断、`Formula.lelong` は実際の積分カレントの任意の一致する局所係数についての定理。
  後者は (173) を使う。既存のカレントへの適用に解消の存在定理は不要。
  `generic_one` は被約超曲面の稠密な正則部分で局所生成元の数が 1 であることを示す。
  `Cusp.singular_example` は y² = x³ が単一の重複度 1 の素因子を与え、原点は特異で Lelong 数が 2 となることを確認する。

III.2.45 の分解を用いる経路では固定版 Oka の証明済みの Cartan の定理を参照する。追加公理はない。
