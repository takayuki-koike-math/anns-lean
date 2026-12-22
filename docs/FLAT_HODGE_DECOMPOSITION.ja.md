# III.2.126　平坦係数の Hodge 分解と Betti 数

ANNS v1.2 p.476。入口は `import ANNS.ChapterIII.FlatHodgeDecomposition`。
[利用例](../Examples/FlatHodgeDecomposition.lean) と [依存・公理の検査](../Verification/FlatHodgeDecompositionAudit.lean)。

以下の宣言は `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham` にある。
純次元の複素アトラスで、`u` は指定したユニタリ平坦構造、`g` は底の計量、`hg` はその Kähler 条件とする。

## どの同型を使うか

* `corollary_2_126 g u hg k p q` はコンパクトな場合の四つの同型の存在と標準性をまとめる。各同型を直接使うには次の名前を指定する。
* `decomposition g u hg k` は p+q=k の Dolbeault 群の族を平坦接続の de Rham 群 `Group u k` に送る線形同型。有限積は p=0,…,k の直和を表す。逆向きには `.symm` を使う。
* `pureMap_value` は D 閉な代表でこの写像を計算し、`pureMap_range` はその型の代表を持つ類がちょうど像であることを示す。`metric_independent` では III.2.125 によって代表の差を処理し、底の Kähler 計量を変えた二つの線形同型を写像として比較する。平坦構造は固定する。
* `symmetry` は共役線形で、値域は双対束の逆の型。`scalarSymmetry` は自明な直線束の同一視も含む。

## 平坦切断の層と特異コホモロジー

`sheafComparison u b k` と `abelianComparison` は II.3.65 の局所分解の定理を、型ごとに表示した全微分複体に適用する。局所完全性は平坦枠上の凸な座標球で動径ホモトピーを使って証明した。`parallelSections` と `parallelSections_value` は比較に使った層の切断を、各平坦枠で局所定数の元の束の切断として読み出す。これは II.3.83 の平坦切断の記述をこのアトラス上で実現する。座標系を替えた二つの積分写像の一致はここで主張しない。

スカラー係数では `scalar_rank` と `frameConstants` で定数層を同定し、II.3.65 の `constantsSingular` と I.8.54 の比較を使う。`singularDecomposition` は通常の特異コホモロジーからの線形同型。`singular_hodge_sum`、`b_one`、`odd_betti_even` はその次元についての式である。三角形分割のデータを入力する必要はない。

## Kähler 形式のべき

`omegaPower_succ` は基本形式との外積で各代表を与える。`down_up` と `lower_power` は Lefschetz 作用素の交換関係と反復公式。`wedge_harmonic` は III.2.106 の恒等式から調和性の保存を示す。これらを定数 1 に適用し、非空なら第 0 乗から最高次までのすべてについて `dolPower_ne_zero`、`kahlerClass_ne_zero`、`singular_power_ne_zero` を得る。本文の積分の議論と同じ非消滅を導き、連結性の仮定も省いた。`kahlerClass_value` は de Rham 類が実際にこの外積で表されることを保証する。
