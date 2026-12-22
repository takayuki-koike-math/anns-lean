# III.2.119　小平消滅定理

ANNS v1.2 p.471。入口は `import ANNS.ChapterIII.Kodaira`。
[用例](../Examples/Kodaira.lean) と [依存検査](../Verification/KodairaAudit.lean)。

## 定理の選択

`ANNS.ChapterIII.ComplexGeometry.Kodaira.theorem_2_119` はコンパクトな Hausdorff 複素多様体と正曲率の Hermitian 直線束に対する定理。結論 `Cartan.PositiveVanishing` は全ての正次数で II.3.61 の大域切断の右導来関手の値が零対象という条件である。`canonical_vanishes` で次数を指定できる。

複素次元が一定なら `HolBundle.Presentation.Hodge.theorem_2_119_pure` を直接使える。`canonicalTwist` は III.2.14 の Ωⁿ(L) で、`kodaira_linear` は III.2.116 の複素線型コホモロジーの零性、`kodaira_dol` は Dolbeault 群の零性を与える。次元零と q > n も含む。

## 証明と再利用

* `Hodge.asDistribution` は任意階数の束、任意の双次数で L² 完備化から座標カレントへの線型写像を与える。III.2.113 の係数評価により各テストへの作用が連続で、稠密性から貼り合わせが従う。`distribution_graph` は完備計量で弱 ∂̄ のグラフをカレントの等式に移す。
* コンパクトな場合、`primitive_current` と `vanishing_of_bound` は III.2.107 の解を III.2.116 で使用する。解の滑らかさを仮定しない。
* `curvatureMetric_kahler` は正の直線束の曲率自体が Kähler 計量を定めること、`eigenvalue_curvature` と `gamma_curvature` は固有値が全て 1、最初の q 個の和が q となることを示す。`nakano_curvature` は (n,q) 次の作用素の値そのものが q 倍となる公式。
* 複素次元が混在するとき、`Kodaira.piece` は次元ごとの開閉部分。局所定数性とコンパクト性から空でない部分は有限個である。`LocalIsomorphism.positive` で滑らかな計量と曲率の正値性を制限する。`Kodaira.canonicalSheaf` は各部分上の標準束ひねりの切断層を開閉埋め込みで直像し、有限直和を取ったもの。Oka の `Grauert.FiniteComparison.cohomology` と II.3.66 で直像への移行を証明し、加法的コホモロジー関手で直和を扱う。

新たな外部入力はない。III.2.113 の特異計量の正則化仮定にも、III.2.120 の調和代表にも依存しない。
