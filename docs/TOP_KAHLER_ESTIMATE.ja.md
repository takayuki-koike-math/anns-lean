# III.2.111　最高正則次数での L² 評価

ANNS v1.2 p.463。入口は `import ANNS.ChapterIII.TopKahlerEstimate`。
[利用例](../Examples/TopKahlerEstimate.lean) と [依存検査](../Verification/TopKahlerEstimateAudit.lean)。

`ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_111` の反正則次数は q+1 で、1 から n の範囲を取る。純次元 n の多様体、正曲率の滑らかな直線束、与えられた Kähler 計量 g を用いる。別の完備 Kähler 計量の存在と閉性、最小の q+1 個の固有値の和による商の可積分性を仮定する。解の L² ノルムの二乗と右辺の積分はともに元の g による。`estimate_rep` では任意の a.e. 代表で積分を書ける。

## 原文との対応

* 与えられた計量が完備なら `complete_2_111` は III.2.108 と (184) を使う。
* 一般の場合、`Fundamental.Metric.perturb` は g + t² G を与える。G が完備なら t > 0 で接ベクトルの長さの比較が道の長さ、拡張距離の比較を与え、Cauchy フィルターを G に移すことができる。連結成分をまたぐ無限距離も許す。`perturb_compact` は体積比を任意のコンパクト集合上で 1 に近づける。
* `changeL2`、`section_change`、`change_weak` が計量間の写像と弱 ∂̄ の両立を示す。III.2.110 の (185) をノルム、(186) を逆曲率に使い分け、`complete_comparison` で摂動量によらない右辺を得る。
* 原文後半の対角部分列の代わりに、コンパクト台付き試験形式を固定する。Hodge 星で移した試験形式と形式随伴が両立し、台上の体積比の上限 C だけの損失で評価を移せる。`original_test_bound` は C を 1 に下げて元の評価を得る。`L2Existence.maximal_test_range` は試験作用素のグラフ閉包と Hahn–Banach によって元の最大作用素の解を与える。元の計量に完備性や同時近似性を課さない。
