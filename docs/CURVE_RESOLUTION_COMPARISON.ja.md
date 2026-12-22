# 曲線の正規化と解消によらない交点数

ANNS v1.2 pp.488–489、III.2.142–144、(199)。 `import ANNS.ChapterIII.CurveResolutionComparison`。[用例](../Examples/CurveResolutionComparison.lean) と [依存検査](../Verification/CurveResolutionComparisonAudit.lean) を参照してください。以下の交点数の名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection` です。

## 解消の指定を省く場合

- `curveDegree c h b` はコンパクトな解析曲線に対する直線束の次数和です。引数は曲線の条件 c、多様体の条件 h と純 2 次元性 b です。
- `divisorPair h b` はコンパクト台を持つ符号付き因子と任意の因子の交点数です。`divisorPair_curve` は被約な曲線の場合の一致です。
- `transverse_count` は III.2.143 の横断性と被約性から交点集合の有限性と計算式を返します。
- [従来の指定方法](SURFACE_INTERSECTIONS.ja.md) との照合には `curveDegree_eq` と `divisorPair_eq` を使えます。解消・三角形分割・計量を同時に変える場合は `period_independent` を使います。 (198) のカレント積分から (199) の周期への直接の比較は残っています。

## 存在と一意性の証明

1. Oka から接続した正規化 III.2.167 を使います。有限写像の局所次元不等式 III.2.54 により、正規化の局所次元も 1 以下です。mathlib の局所 Dedekind 環の性質と III.2 の Jacobian 判定を合わせ、零次元の場合を含め滑らかさを導きます。`CurveNormalization.source` は正則部分で同型な固有修正を与えます。一般の特異点解消や主イデアル化を仮定しません。
2. `CurveChange.compare` はコンパクトな滑らかな解消の間で射影と両立する正則同型を作ります。正則部分の比較を延長する際、例外集合の孤立性とファイバーの孤立性を用います。近傍の境界を避けることと、穴あき円板上で局所定数となる有界な指示関数の除去可能性から極限を構成します。さらに各座標で連続延長が正則であることを示します。
3. `Branch.bijective_degree` は点因子の重複度と Picard 群上の加法性から次数の一致を示します。`number_independent` と `pair_independent` は任意の二つの選択に適用できます。台の横断性は不要です。


局所次元 1 以下の被約複素空間では、[正規化写像を点ブローアップの塔に分解する定理](CURVE_RESOLUTION_TOWER.ja.md) を使えます。無限個の特異点があっても一般の解消の存在を仮定しません。
