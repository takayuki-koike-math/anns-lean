# III.2.124　平坦係数の調和形式

ANNS v1.2 p.475。入口は `import ANNS.ChapterIII.UnitaryHodgeTheory`。
[利用例](../Examples/UnitaryHodgeTheory.lean) と [依存・公理の検査](../Verification/UnitaryHodgeTheoryAudit.lean)。

`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge` を開き、`g` を純次元の基礎多様体の計量、`hg : g.Kahler`、`u : P.IsUnitaryFlat` とする。まとめた命題は `proposition_2_124 g u hg k p q`。

* `formula_188 g u hg U` は任意の開集合の滑らかな混合形式上で Δ = 2□ = 2□′。III.2.106 の交換関係、III.2.123 の零曲率を使う。`total_formal` はコンパクトな場合に随伴の積分等式を与える。
* `sumEquiv P U k` は全次数 k の形式の型分解。各局所係数を抽出し、座標と枠を同時に変換したときの整合性を証明した。`harmonicSum g u hg k` は調和部分への制限。添字は `i : Fin (k+1)` で、有限直和を有限個の成分の族として実装した。次元を超える型も零空間のまま残せる。
* `conjugateDual g u hg p q` は (p,q) から双対平坦束の (q,p) への共役線形同型。III.2.121 の `Partners.metricDual` を使う。両側で同時に正規直交となる枠で微分と随伴を比較し、逆写像を双対側で構成した。`conjugateScalar g hg p q` は自明な階数 1 の束とその標準的な自己双対性を使う。

有限次元性には III.2.120 の結果を使う。式 (188)、型分解、双対への共役はその有限次元性に依存しない。
