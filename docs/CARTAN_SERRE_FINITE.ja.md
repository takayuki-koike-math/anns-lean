# III.2.174　Cartan–Serre の有限性

ANNS v1.2 pp.513–514。入口は `import ANNS.ChapterIII.CartanSerreFiniteness`。
[利用例](../Examples/CartanSerreFiniteness.lean) と [依存検査](../Verification/CartanSerreFinitenessAudit.lean)。

`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.theorem_2_174`
はコンパクト複素空間と連接解析層について全次数の有限次元性と Hausdorff 性を与える。非被約構造を許し、次数 0 も含む。`finite_hausdorff_of_support` は台だけがコンパクトな場合にも使える。

* `cohomology` は II.3.61 の右導来関手の値。`linearComparison` は II.3.66 の比較と元の複素定数の作用が両立することを示す。
* 原文 p.513 に記されたもう一つの経路である Grauert の定理を用いる。Oka 0.64.0 の `Oka.Grauert.cartan_serre_support_thickening` に、非被約構造とスカラー作用を含むデータを渡す。
* `topology` は有限次元複素ベクトル空間の標準位相。`comparison_quotient` は Fréchet 空間の間の連続線形写像とその余核からの線形同型を与えると、I.6.55 によって像の閉性および商位相との一致を示す。原文の特定の被覆による Čech 表示の構成はこの証明に含まない。

CartanSerreQuotient、CartanSerreScalars、CartanSerreFinite、CartanSerreHausdorff は Oka 側の ANNS 接続コードをそのまま利用している。
