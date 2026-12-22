# III.2.206　係数類による消滅判定

ANNS v1.2 pp.552–554 の (239)–(243) から補題 III.2.206 に対応します。`import ANNS.ChapterIII.FlatFiberVanishing` の名前空間 `ANNS.ChapterIII.FiberExpansion.Line` を使います。[利用例](../Examples/FlatFiberVanishing.lean) では原文の厳密不等号で円板への制限を取り出せます。

## 使い方

* 底はコンパクト連結 Hausdorff 第二可算な複素多様体です。原文のコンパクト Riemann 面を含みます。単位的平坦な直線束の類が非捩れであるとします。
* `HOne P A` は II.3.61 の導来関手で定義した H¹ です。`Represented P A c` は本文のように指定した被覆で c の Čech 代表が取れていることです。`represented_of_leray` は Leray 条件のもとで全ての類についてこれを与えます。
* `power_picard` で次数 ν の係数の値をとる層の類が −ν 倍であることを確認できます。`coefficient_apply` で代表を選んで計算でき、`coefficient_restriction` は制限との両立を与えます。
* `class_full` は α = 1 で四領域すべて、`class_plane` と `class_star` は α > 0 で全平面と穿孔平面、`class_disc` は円板と穿孔円板で 0 < s ≤ αr のときの制限について、類が零であることと全次数の係数類が零であることの同値です。

## 証明と出典

Oka 接続第85〜90分冊の42ファイルを採用しています。III.2.204 の商距離で定まる下極限には `alpha_eq`、`alpha_picard`、`Overlap.intrinsic` による選択独立性があります。指数下界との同値は `Rate.Data.positive_iff` です。次数零を分離し、正負の次数に対する Cauchy と上田の評価により正則な和を作ります。細分後に得た和から元の被覆上の方程式を解くのが `Overlap.converges` です。次数 1 の比較単射と制限により導来関手の主張に戻します。
