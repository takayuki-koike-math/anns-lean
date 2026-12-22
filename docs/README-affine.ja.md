# III.2.55 と任意次元のアフィン部分空間の配置

[第III章](CHAPTER_III.ja.md) · [配置空間](README-configuration.ja.md) · [Lean の用例](../Examples/AffineDomains.lean)

## 結果

任意の有限次元複素ベクトル空間の開集合について、任意の有限個の複素アフィン部分空間との交わりが同時に部分複体となる三角形分割を構成しました。超平面の交わり方の制限、一般位置の仮定はありません。空集合、全空間、余次元が 2 以上の部分空間も許します。

- `complex_affine_arrangement` は開集合 V と複素アフィン部分空間 Pⱼ から、`Triangulates (univ : Set V) (fun j => Subtype.val ⁻¹' (P j : Set E))` を与えます。
- `complex_affine_cells` はベクトル空間全体で局所有限な族を扱います。族が V 内だけで局所有限な場合は対象外です。開埋め込みによる座標系を介して利用できます。
- `theorem_2_55_affine` は、実ベクトル空間への開埋め込み e があり、A と各 Bⱼ の像への所属がアフィン部分空間族への所属で決まる場合に、元の III.2.55 の `Triangulates A (fun j => (vanishing R A).j '' B j)` を与えます。有限和や共通部分が例です。`theorem_2_55_discrete_domain` は e があり A が離散的なら使えます。一般に `theorem_2_55_discrete` は周囲が任意次元の三角形分割可能な複素空間で A が離散的な場合に使えます。
- `affine_signs` は局所有限な実アフィン超平面族の正・負・零の全ての判定を保存します。各開単体内では同じ判定になります。従って有限個の閉半空間で切り出した凸多面体や有限和にも使えます。
- `triangulable_open` は Hausdorff な三角形分割可能空間の任意の開部分集合が三角形分割可能であることを示します。`subordinate_open` では、開集合の任意の近傍被覆に各閉単体を従属させ、元の各開単体の跡に対する整合性も保ちます。
- `theorem_2_55_open_configuration` では`theorem_2_55_configuration` で要求した「開領域の補集合が座標条件と対角条件で記述される」という仮定が不要になりました。配置空間の任意の置換不変な開領域を扱えます。

この構成はアフィン配置に対する III.2.55 とその一般位相的な拡張を与えます。純次元複素多様体で解析的部分集合とその上の有限個の解析的部分集合に同時に適合する分割には [`theorem_2_55_global`](CHAPTER_III.ja.md#triangulations) が使えます。

## 使い方

```lean
import ANNS.ChapterIII.AffineDomains
import ANNS.ChapterIII.OpenConfigurations

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Triangulations

#check complex_affine_arrangement
#check complex_affine_cells
#check theorem_2_55_affine
#check theorem_2_55_discrete_domain
#check theorem_2_55_discrete
#check theorem_2_55_open_configuration
#check affine_signs
#check flat_family
#check triangulable_open
#check subordinate_open
```

先頭 6 件には `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.`、末尾 4 件には `ANNS.ChapterIII.Triangulations.` が付きます。`Examples/AffineDomains.lean` に用例を収めました。

## 証明

1. 局所有限な三角形分割を、指定の被覆で十分小さくなった頂点を固定しながら相対的に重心細分します。ここで頂点の固定とは、その頂点を含む任意の閉単体がいずれかの被覆要素に入ることです。固定されていない頂点を含む単体は通常の重心細分となり、元の各重心座標の振幅が幾何級数的に減少します。局所有限性により各点の近傍で次元を一様に抑えられるので、開集合の各点の近くで分割は有限段後に変化しなくなります。安定した閉単体を貼り合わせます。
2. 実アフィン超平面の両向きの符号を使い、各点の正の試験の集合を記録します。全座標の整数格子の試験も加えることで閉胞体はコンパクトになります。各符号の領域に一つ点を選び、包含関係で並んだ領域の代表点を頂点とします。代表点から半直線を延ばして境界に到達し、有限個の下位の領域への帰納法で重心座標を得ます。上位では正、下位で零となる試験から最上位の重みを復元できるので、座標は一意です。
3. アフィン部分空間を定義する実超平面を単純に任意に選ぶと、局所有限性を失うことがあります。方向部分空間で割った商空間において、基点のノルムを実現する双対ベクトルを正規化した座標関数に加えてこの問題を避けました。各試験に零点 x があれば元の部分空間にもノルムが 2‖x‖+1 未満の点が存在します。
4. 開領域では第 1 段の一般論を適用します。配置空間では各商単体の点を座標の置換を除いて同じ単体に持ち上げられることを先に確認します。

[検証記録](VERIFICATION.md)
