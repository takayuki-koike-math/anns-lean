# III.2.88　Fornæss–Narasimhan の正則円板判定

ANNS v1.2 p.450。入口は `import ANNS.ChapterIII.HolomorphicDiskCriterion`。
[利用例](../Examples/HolomorphicDiskCriterion.lean) と [依存検査](../Verification/HolomorphicDiskCriterionAudit.lean)。

`ComplexGeometry.AnalyticGeometry.Potentials` の `Disk R` は III.2.23 の `Tangent.diskAtlas.object` から R への局所環付き空間の射。`DiskTest R u` はすべてのそのような射に対し、合成が複素平面の開単位円板上で I.9 の意味で劣調和となる条件である。`Atlas.readOpen` は型を ℂ 上の関数に戻すため円板外に −∞ を代入する。平均不等式の対象は円板内に限る。

## 追加の入力を必要としない範囲

* `disk_necessary` は任意の複素空間に対する必要性。III.2.87 の `pull_psh` と単位円板の座標を使う。
* `ComplexGeometry.Atlas.theorem_2_88` と `disk_criterion_manifold` は多様体の場合の両方向。チャートの像に収まるアフィン円板を射にして逆向きを示す。`Plurisubharmonic.Slice.small_mean` ではすべての下側切断について円周平均を変数変換した。
* `disks_at_smooth` は被約空間の各正則点で逆向きを与える。開埋め込みに沿って構造層の切断を対応させる `image_chart` と、その像に局所延長を移す `open_push` を使う。
* `disk_factor`、`disk_equiv`、`disk_test_reduction` は、円板が被約であるため被約化への持ち上げが一意に存在し、判定条件が変わらないことを示す。`disk_criterion_smooth_reduction` は被約化が多様体ならもとの空間が非被約でも両方向を与える。

## 特異点の補題と使用箇所

`SingularDiskInput` は [FN] J. E. Fornæss and R. Narasimhan, *The Levi problem on complex spaces with singularities*, Math. Ann. **248** (1980), 47–72、および [GPR] *Several Complex Variables VII*, Chapter V, Theorem 1.5 に対応。領域の連接イデアルで定めた被約な局所モデルの**特異点**において、上半連続な関数がすべての正則円板上で劣調和ならその点で多重劣調和な局所延長をもつ、という片方向の命題である。

`disks_at_singular` がこの引数を直接受け取る。`disks_reduced` が正則点と合わせ、`theorem_2_88` と `disks_iff` が非被約空間まで扱う。[特異点の証明](FORNAESS_NARASIMHAN.ja.md) の `DiskExtension.singular_disk_input` がこの引数を与える。原文の主張は `DiskExtension.theorem_2_88` で直接利用できる。
