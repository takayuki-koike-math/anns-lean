# III.2.209　引き戻しと積による H¹ の表示

ANNS v1.2, pp.555–556、式 (246)。[利用例](../Examples/FlatFiberTensor.lean) では `import ANNS.ChapterIII.FlatFiberTensor` を用います。Oka 接続第103〜105分冊を収録しました。前段は[周期係数と基底の H¹](FLAT_FIBER_PERIODS.ja.md)です。

## どの定理を使うか

`ANNS.ChapterIII.FiberExpansion.Line` の `equation_246` は

H¹(Y,O) ⊗[ℂ] O(A⁽ᵐ⁾) ≃L[ℂ] H¹(V,O)

を与えます。左辺は代数的テンソル積に純テンソル写像による商位相を入れ、正則関数には広義一様収束の位相を入れます。基底の一次元性から `TensorOne.coordinate` で後者の位相を回収します。右辺は II.3.61 の右導来関手と式 (218) の位相です。

* `equation_246_pure` は純テンソルの像を、基底からの引き戻しと冪座標の関数との積で記述します。`equation_246_restrict`、`equation_246_symm_restrict` は領域の制限との可換性です。
* `product_of_good` は有限良被覆の平坦な枠から共通の自明化を選び、III.2.205 と III.2.209 を同時に与えます。自明化を指定する場合は `product_formula` を用います。コンパクト連結で標準束が自明な曲線が対象で、格子による具体的な表示には `lattice_product`、`lattice_disc` を使えます。
* `disc_classification` は通常の円板と穿孔円板の両方で使えます。分離性は有限位数または α = 1 と同値で、有限次元性は非捩れかつ α = 1 と同値です。このとき次元は 1 です。`separated_infinite_iff_torsion` は分離かつ無限次元となる場合を特徴づけます。
