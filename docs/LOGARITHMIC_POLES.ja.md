# Mini-Exercise III.2.89　有限個の正則切断の自乗和

ANNS v1.2 p.451 と Appendix の III.2.89。入口は `import ANNS.ChapterIII.LogarithmicPoles`。
[利用例](../Examples/LogarithmicPoles.lean) と [依存検査](../Verification/LogarithmicPolesAudit.lean)。

`ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89` は R の構造層の大域切断を任意の空でない有限添字型で受け取る。`logSections_pole` が値 −∞ と共通零点の同値、`logSections_eval` がそれ以外の点での実対数による式。`log_sections_on` は開集合の局所切断にそのまま使える。

1. `lift_family` は各点の近くで切断の値をまとめて正則関数に持ち上げる。切断は非被約でももとの構造層から取り、`ThickModel.value_eq` によって被約化での値と照合する。
2. `Plurisubharmonic.Poles.log_psh` は各アフィン複素直線上で Mini-Exercise I.9.5 を適用する。恒等的に零となる直線も許す。
3. Mini-Exercise I.4.10(i) の凸性と座標ごとの単調性を `Jensen.extended` に渡す。下側切断と減少極限は III.2.85 の証明を共用する。
4. `exp_cut` により、切断した対数を指数関数に戻した各項は exp(−m) と絶対値の二乗の大きい方となる。`sum_limit` と `compose_eq` が有限和の極限と対数の厳密な下位集合を比較し、同時に零となる点でも所定の値を得る。

`ComplexGeometry.Atlas.log_sum_on` は多様体上の局所定義方程式への応用であり、方程式が空の場合は恒等的に −∞ とする。追加の外部入力はない。[FN] の円板判定も特異点解消も使わない。
