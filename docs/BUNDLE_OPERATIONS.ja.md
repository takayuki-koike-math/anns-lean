# 正則束の演算から原点のブローアップまで

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 の pp.404–409 に対応します。名前空間は `ANNS.ChapterIII.ComplexGeometry` です。[利用例](../Examples/BundleOperations.lean)と[依存関係の検査](../Verification/BundleOperationsAudit.lean)があります。

## 正則束の演算と直線束

`HolBundle.Presentation` で各点のファイバーを指定して正則束を作ります。線形写像の束は [III.2.13](BUNDLE_MORPHISMS.ja.md) で導入したものです。局所基底や有限集合の列挙の選択に依存する係数表示と、実際のファイバーや層の写像とを区別します。

- `Dual.bundle P` のファイバーは複素線形双対です。`Dual.transpose` が遷移の逆転置を与え、`Dual.iso_apply` は開集合を制限した後の切断の評価を点ごとのペアリングに一致させます。
- `Tensor.bundle P Q` のファイバーは代数的テンソル積です。mathlib の `Module.evalEquiv` と `dualTensorHomEquiv` を通して双対からの線形写像に移り、II.3.103 の `GeometricDescent.Operators.tensorIso` を再利用します。`Tensor.iso_pure` は層化テンソル積の純テンソルを順序も含めて照合します。
- `DirectSum.bilimit` は切断の層の直和の普遍性です。`Exterior.bundle` は次数 k の外冪で、`Exterior.pack_apply` が小行列式を与えます。`Exterior.determinant_transition` は最高次外冪の遷移を行列式で計算します。階数 0 も対象です。
- `HolBundle.Line.picardIso` と `cechIso` で、正則直線束の同型類、Picard 群、単元層の Čech 1 次コホモロジーを加法群として同一視します。`bundle_tensor`、`bundle_dual`、`bundle_zpower`、`bundle_zero` が演算の対応です。`cech_transition` は II.3.104 の代表を正則枠の遷移関数で評価します。

## III.2.14 と正則 p 形式

`Tangent.bundle h` は純次元の仮定 `h : A.Pure n` のもとで III.2.6 と同じ mathlib の接束とアトラスを使います。`partialZ`、`dz` は座標の多様体微分による局所枠の値で、`duality` が双対性を与えます。次元が異なる場合は該当する次元の部分ごとに使います。`omegaWithZero` は Ω⁰(E) と正則切断の層、`canonicalIso` は標準束の切断の層と最高次の正則形式を結びます。`canonical_cech` は座標変換のヤコビ行列式です。ここで扱う Ωᵖ は正則形式の層です。

## III.2.14–15 と式 (144)

`Tautological.bundle b` は任意の座標同型 `b : E ≃L[ℂ] H (n+1)` から得られます。点 ℓ のファイバーは ℓ 自身です。`section_generator` が局所正則切断 Z/Zʲ、`transition_mk` が Zᵏ/Zʲ に対応します。`incidenceHomeo` は全空間の位相を閉部分集合 {(ℓ,v) | v ∈ ℓ} の位相と照合します。

`beta b` は第 2 射影です。`proper` は射影空間のコンパクト性と接合集合の閉性から従います。`formula_144` の座標で `coord` とその逆が正則であること、零切断が余次元 1 の複素部分多様体であること、誘導された複素構造で射影空間と双正則であることを示しました。`local_iff` は局所双正則性が成立する点を正確に記述します。n = 0 の場合は `curveIso` が全体の双正則同型です。

このファイル群の III.2.15 はベクトル空間の原点の場合です。一般の多様体での貼り合わせと座標独立性は[一般多様体の一点ブローアップ](POINT_BLOWUPS.ja.md)で扱います。この範囲に外部仮定は追加していません。
