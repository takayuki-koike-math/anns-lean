# III.2.104　正則関数の有限系と Lelong 数

ANNS v1.2 pp.457–458。入口は `import ANNS.ChapterIII.LelongIdeals`。
`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong` を開く。

- `remark_2_104` は局所切断族と値の対応 `SystemValues`、少なくとも一つの非零な芽を仮定する。
  近傍を縮めたとき、対数とその ddᶜ のどちらの Lelong 数も同じ `orderMin` となる。
  零の芽には位数 ∞ を与え、有限性を `min_finite` で確認してから自然数に直す。
  上界に有限和の Taylor 評価、最小位数を与える項に非零の斉次成分を検出する直線を使う。
- `system_generic` が既約超曲面に沿う一般値を、`system_divisorial` がその下限を計算する。
  大域カレント `currentOfSystem` は各点で少なくとも一つの非零の芽を持つ系に対して使う。
  開部分多様体上で適用する場合はその開集合を基礎空間に取る。
- `SystemValues.change` は二つの生成系の関係を両向きの正則な係数行列で表し、
  小近傍でそれぞれの行列を抑える。`SystemValues.difference` は共通零点の一致と差の有界性、
  `min_independent` は極大イデアルの冪との比較から消滅次数の一致を与える。
  `Plurisubharmonic.LelongNumber.DifferentIdeals.strict_with_bounded_difference` では
  (z²,w²) が (z²,w²,zw) の真部分イデアルで、対数の差が零点の外で 0 と log 2 の間に入る。
- `AnalyticSingularities.levels` は局所ポテンシャルが正の定数倍の対数と有界差を持つ場合に、
  Lelong 数の上位集合の解析性を各階の対角微分の零点に帰着する。III.2.103 の一般の解析性入力は使わない。
  `AnalyticSingularities.residual` はこの場合の残余条件と全素因子の係数消滅の同値。
- `Siu.PlaneExample.residual_example` は ℂ² 上の ddᶜ log(|z|²+|w|²) について
  原点とその外での値、全ての素因子の係数の消滅、残余条件、各座標での閉性・半正性と原点で連続な係数表示の不存在をまとめる。
  III.2.100 の大域的なポテンシャル同値類と座標カレントで構成した。
  試験形式の強双対で対応する正閉カレントを与えた場合には `Siu.PlaneExample.decomposition` が (0,T) を返す。
  `Plurisubharmonic.PotentialCurrent.HasAt.zero_of_continuous` では連続な係数行列を局所的に定数行列で抑え、
  III.2.82 の分布による判定を使ってポテンシャルの有限性と Lelong 数の消滅を示した。

III.2.104 で挙げられる [Ts2]、[Bouc] は原文の背景説明。因子類の Zariski 分解に関する追加の定理は仮定していない。
