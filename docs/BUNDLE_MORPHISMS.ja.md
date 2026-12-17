# 階数が変わる射を層で扱う

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 の III.2.13（pp.405–406）、III.2.14（積束）、III.2.16（pp.407–408）に対応します。[利用例](../Examples/BundleMorphisms.lean)と[宣言・依存関係の検査](../Verification/BundleMorphismsAudit.lean)があります。

## 例を再現する

`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump` で複素直線上の二つの正則な積束を使います。

* `remark_2_13` は各点で階数 1 の二つの射 $t\mapsto(t,zt)$ と $(u,v)\mapsto v$ の合成を計算します。原点で合成の階数は 0 になります。`scalar_obstruction` は恒等射の正則関数倍でも同じことが起こることを示します。
* `no_kernel_trivialization` はファイバーごとの核を連続に自明化することが、どんな添字集合を使っても不可能と示します。原点で 1 に達する連続局所切断が存在しないためです。
* 層の射 `φ` は式 (143) と積束の切断による実際の z 倍です。`divisible_iff` は原点での正則な割り算を用います。`kernel_zero`、`image_scalars`、`image_rank` は核が零で像が階数 1 の自由層であることを示します。`inclusion_zero` は像の包含の原点ファイバーが零、`image_not_subbundle` はそこで単射でないことを示します。
* `C` はこの射の圏論的な余核です。任意の層の射について II.3.58 を介して茎の商と余核の茎を同一視する `QuotientStalk.comparison` を使います。`stalk_off`、`stalk_origin`、`representative` は原点外で零、原点で ℂ、同型の値が代表元の原点での値であることを与えます。`counterexample` は余核が連接かつ有限型で局所自由でないことを、無限階数も除外して示します。

## Hom 束

`HolBundle.Presentation.HomBundle.bundle P Q` のファイバーは実際の複素線形写像です。`iso` はその正則切断の層と層 Hom の同型で、II.3.103 の `GeometricDescent.Operators.iso` に帰着します。`holomorphic P Q U` の左辺は開集合 U に制限した層の間の射です。開集合上の切断だけを見た加群準同型とは区別しています。`over_apply` と `over_comp` は小開集合での作用と合成、`global_value` は大域切断の点での値を扱います。いずれも局所定階数を仮定しません。

## 自明性と連接性

`example_2_14_trivial` は階数 0 も含む積束の切断の層を自由層と同一視します。`Presentation.trivial_iff_frame` は大域正則枠の存在との同値です。III.2.16 の `corollary_2_16` と `coherent_sequence` は局所環付き空間表示で階数が成分ごとに異なる場合も扱います。自由層の連接性を III.1.39–41、III.2.5 から使い、被覆による局所性は Oka 0.64.0 の `Oka.Grauert.Locality.coherent_of_cover` を III.1.36 の比較を通して使っています。`HolBundle.Object.maps` で束の切断の層に直接適用できます。以上に新しい外部仮定はありません。
