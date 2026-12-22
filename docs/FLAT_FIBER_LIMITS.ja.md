# III.2.206–208　平坦直線束の係数・臨界半径・自然位相

原文は ANNS v1.2 pp.553–555 です。`import ANNS.ChapterIII.FlatFiberLimits` の主な名前空間は `ANNS.ChapterIII.FiberExpansion.Line` です。[利用例](../Examples/FlatFiberLimits.lean) から必要な結論を取り出せます。

## 係数写像を任意の類で使う

[III.2.206 の係数判定](FLAT_FIBER_VANISHING.ja.md) を、本文の座標被覆から直接使えます。底の被覆の各成員が複素平面の開集合に正則座標を持つ条件が `PlaneCover P` です。次元 1 のチャートから `planeCover_of_charts` で構成します。

* `PlaneOpen.stein` と `patch_stein` で底とファイバーを含む開集合の Stein 性を示し、`bundle_leray` と `represented` で II.3.61 の H¹ の全ての類に Čech 代表を与えます。
* `coeff` の計算には `coeff_formula`、制限には `coeff_natural`、判定には `coeff_criterion`、`coeff_full`、`coeff_disk` を使います。自然位相と可算な座標被覆による商位相の一致は `quotient_coordinates` です。

## 非分離な類を一つ選ぶ

底はコンパクト連結 Hausdorff 第二可算複素多様体、束は非捩れなユニタリ平坦直線束で、有限良被覆による表示を使います。原文のコンパクト Riemann 面を含みます。指標 α は [III.2.204](UEDA_ESTIMATE.ja.md) の距離から定まります。

* III.2.207 の `asymptotic` は α = 0 のとき式 (245) で全空間に一つの類を作ります。全空間でも任意の正半径の円板・穿孔円板・穿孔全空間に制限しても非零のままです。
* III.2.208 の `intermediate` は 0 < α < 1 と r > 0 のとき円板束上に一つの類を作ります。半径 s の円板・穿孔円板への制限は 0 < s ≤ αr で消え、αr < s ≤ r では非零です。等号での消滅も `disk_threshold` に含まれます。
* どちらの例も全ての係数類は零です。`LimitOfBoundaries` は実際の順序付き Čech 微分の像の列と極限です。`trunc_boundary` が有限打ち切り、`convergence` が収束、`project_critical` が極限の H¹ の類との対応です。
* `Nonseparated` はその類が非零で零の閉包に属し、自然位相で H¹ が非 Hausdorff かつ複素ベクトル空間として無限次元であることです。制限に関する上の非零の全範囲で成り立ちます。

Oka 接続第91〜97分冊の40ファイルを利用し、既存の第90分冊までの結果に組み合わせています。第97分冊が III.2.206 の Leray 条件を座標被覆から導き、第91〜96分冊が III.2.207・208 の臨界半径、極限、位相を扱います。
