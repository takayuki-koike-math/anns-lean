# III.2.205　平坦直線束の四つの領域での正則関数

ANNS v1.2 pp.550–552 の (238) から命題 III.2.205 に対応します。`import ANNS.ChapterIII.FlatFiberFunctions` で `ANNS.ChapterIII.FiberExpansion.Line.classification` が使えます。[利用例](../Examples/FlatFiberFunctions.lean) では関数の値も指定しています。

## 主張

* 底はコンパクト連結 Hausdorff 第二可算な複素多様体です。原文のコンパクト Riemann 面を含みます。単位的平坦な局所枠の開集合ごとに前連結性を使います。原文では空でない有限交叉が可縮な座標被覆を選んでいます。
* `HZero` は構造層の導来関手で定義した H⁰ です。`zero_induced` は切断の点ごとの評価から入るコンパクト開位相を記述します。非捩れのときは `infiniteIso` が定数関数による複素数体との位相線形同型です。
* Picard 群での位数が正整数 m のとき、`trivialization` が各枠を回転させ、全空間上で正則な同一の m 乗関数を与えます。`finiteIso` と `finiteIso_apply` がその関数との合成と逆の連続性を含む同型です。平面、穴あき平面、半径 r の円板と穴あき円板の像は `Laurent.powerImage` で扱います。二つの円板の像の半径は rᵐ です。

## 証明と出典

[Oka 接続一覧](oka-connections.json) の第80〜84分冊を使用しました。ファイバーの Laurent 係数が底に関して正則で、重なりで F の −ν 乗に従うことから、非自明な束に対応する係数を消します。有限位数なら m の倍数の項だけを残して一変数の正則関数に降ろします。逆の連続性には一本のファイバーへの制限と m 乗写像を使います。III.2.206 以降の一次コホモロジーの議論はここには含めません。
