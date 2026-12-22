# III.2.209　有限位数の係数と基底の H¹

ANNS v1.2, pp.555–556。[利用例](../Examples/FlatFiberPeriods.lean) は `import ANNS.ChapterIII.FlatFiberPeriods` で動作します。主な名前空間は `ANNS.ChapterIII.FiberExpansion` です。Oka 接続の第98–102分冊を取り込みました。[対応表](OKA_CONNECTIONS.ja.md) に出典を記録しています。

* `Line.periodic_test` は有限位数によって非共鳴次数に共通の下界を得て、共鳴次数では一点での値を固定して原始切断を評価します。`Line.coeff_ext` と組み合わせて H¹ の二元が等しいことを係数で判定できます。
* `Elliptic.dimension` は III.2.121 の双対と III.2.197 から標準束の自明なコンパクト連結曲線でユニタリ平坦直線束の H¹ を計算します。`Line.off_order` と `Line.equation_241` が消滅、`Line.coeff_periodic` は位数の倍数だけを調べる判定です。
* `Scalar.globalClass_quotient` と `Scalar.BasisOne.coord_continuous` で基底 H¹ の座標の連続性を扱います。`Line.baseCoeff` は遷移関数の該当する冪が 1 のときに基底の H¹ に値を取る係数です。`Line.periodic_coord_eq` はこれによる一致判定、`Line.term_eq_after` は非有限位数の場合の縮小後の判定です。
* `Line.cup` は引き戻しと正則関数の積を表す双線形写像です。`Line.cup_restrict` と `Line.pull_restrict` は制限との可換性です。`Line.term_pull` は引き戻しの左逆が定数項であること、`Line.periodic_coefficient` は (246) の純テンソルに対応する積の全共鳴係数を与えます。

[式 (246) と制限](FLAT_FIBER_TENSOR.ja.md) でテンソル積の位相線形同型と、楕円曲線上の円板・穿孔円板の分類を扱います。
