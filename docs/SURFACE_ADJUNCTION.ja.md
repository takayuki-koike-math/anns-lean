# 法線束、自己交点数と随伴公式

ANNS v1.2 pp.489–490、例 III.2.145 と p.585 の章末問題 III.3(i)。[用例](../Examples/SurfaceAdjunction.lean) と [依存検査](../Verification/SurfaceAdjunctionAudit.lean) を参照してください。 `import ANNS.ChapterIII.SurfaceAdjunction` の後、`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction` を開きます。

## どの仮定から使えるか

* `exercise_3_i_closed` は純 2 次元の X と閉じた複素部分多様体 Z、誘導されたアトラスの純 1 次元性から K_Z ≅ K_X|_Z ⊗ N を与えます。Z の連結性・コンパクト性は不要です。局所有限な既約成分を一度ずつ数えた Weil 因子が `curveDivisor` です。
* `regular_divisor` は被約な有効因子について台の正則部分に入る正則はめ込みに適用できます。原文の「局所定義関数の微分は零でない」を `defining_simple` として示しました。極大イデアルの生成元を持ち上げ、定義方程式と合わせて二つとし、III.2.136 で使った双対数への写像で微分を調べます。
* `example_2_145` は [III.2.144 の交点数](SURFACE_INTERSECTIONS.ja.md) の定義で選んだ任意の解消について、滑らかなコンパクト素因子の自己交点数が法線束の次数に等しいと述べます。この解消の引数には `ANNS.ChapterIII.SurfaceAdjunction` と共に [曲線の正規化](CURVE_RESOLUTION_COMPARISON.ja.md) をインポートし、`Intersection.resolver A.manifold (A.pure_iff.mpr a)` を指定できます。`genus_formula` は 2g − 2 = deg(K_X|_C) + (C.C) です。
* `RegularZero` から始める場合は `exercise_3_i`、`adjunction_pic` が同型と Picard 群での等式を与えます。入力ははめ込みとその像に沿って単純に消える正則切断です。

## 商と枠の比較

`inclusionMap` は多様体の複素微分です。`exact_fibers` と `kernel` で像を同定し、商 `normalFiber` に `quotientIso` を通して正則構造を入れました。`inclusion_holomorphic`、`project_holomorphic`、`normalIso` は束の射を与えます。`real_normal_iso` は I.8.4 の `NormalTube.tangentImage` による商との各点の実線形同型で、`real_normal_project` が商写像の両立性を与えます。

Appendix pp.906–907 の横断方向 w を各点の近傍で選び、接ベクトル v と定義関数 f に対する det[v,w] / df(w) を計算しました。`correction_change` で横断方向の選択と座標の変更を比較し、Čech の余境界による枠の変更として貼り合わせています。正則分裂は仮定していません。

射影平面の標準束と因子束、次数、連結性、零点集合上での種数公式と Fermat 曲線への適用は [章末問題 III.3(ii)–(iii)](SMOOTH_PLANE_CURVES.ja.md) にあります。
