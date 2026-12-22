# 曲線の次数、章末問題 III.2 と Riemann–Roch

ANNS v1.2、式 (197) p.488、(219)・(220) p.517、章末問題 III.2 p.585、Appendix pp.905–906。[利用例](../Examples/CurveRiemannRoch.lean) は `import ANNS.ChapterIII.CurveRiemannRoch` で完結します。以下では `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` を開きます。

## 標数と次数

`CurveIndex` の `index R` は II.3.61 の H⁰、H¹ による Euler 標数です。H⁰ は大域切断の評価関手と同一視します。コンパクト連結 Riemann 面では `algebraicDegree b` が χ(L) − χ(O) を加法準同型として与えます。定義と加法性に三角形分割や一意化は使いません。

`divisor_value` は [D] の次数と係数の総和を結び、`pointSupport` と `mass_sum` は素因子の添字を台に属する点へ移します。[III.2.141](CURVE_DEGREE.ja.md) の向き付き三角形分割に対し、Pic⁰ の可除性から二つの次数が符号を除いて一致します。単純零点の指数が正になるよう `Picard.Curve.complexSign` で二つの向きから選びます。

* `Picard.Curve.point_sum` が (197) です。`formula_197_curvature` は (196) の曲率の周期との一致を与えます。任意の向きなら `absolute_count` を使えます。滑らかな三角形分割のパラメータ表示から向きを計算する処理は含みません。
* 射影直線では一点の因子の束と超平面束を比較し、`formula_197_projective` で III.2.25 の規約に一致します。

## Appendix と Lean の対応

1. `exercise_III_2_i` は III.2.127 と III.2.121 から χ(O) = 1 − g、h⁰(O) = 1、h⁰(K) = g を示します。
2. `exercise_III_2_ii` は任意の点 p に対し E が有効な表示 L ≅ [E − np] を得ます。主部を一点ずつ追加し、χ が正になる段階の非零正則切断を用います。局所係数が作る有効因子と束の遷移関数を比較します。得た同型で [E − np] の標準有理型切断 `sigma` を用い、その非零性を検査します。局所表示は (165) です。証明は Riemann–Roch に依存しません。
3. `point_sequence` と `exercise_III_2_iii` は O(D) を点のイデアルと O(D+p) のテンソル積と同一視し、その積写像の余核を調べます。点の外で零、点では枠の像が生成元です。評価写像で係数を定数に落とし、切断次元 1、制限写像の全射性と高次消滅を導きます。長完全列から χ の増分は 1 です。D に有効性は仮定しません。
4. `exercise_III_2_iv` は層コホモロジーでの (220) です。`riemann_roch` は h⁰˒¹ を種数に取り、`formula_220` は曲面モデルの種数を使います。双対性により χ(K) = −χ(O) なので `formula_219` も従います。III.2.178 の被覆の分類は独立の主張です。

負次数の切断消滅は `negative`、次数が 2g − 2 を超える場合の H¹ 消滅と切断次元は `high_degree`、`linear_system` です。
