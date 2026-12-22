# III.2.138　Pic⁰ の複素トーラス構造

[利用例](../Examples/PicardTorus.lean) には `import ANNS.ChapterIII.PicardTorus` を使います。名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus` です。原文は ANNS v1.2 p.486 です。

中心となる `proposition_2_138 g hg h` は、コンパクト複素多様体の一つの純次元表示と Kähler 計量について、次の三つをまとめた命題です。`h` は `example_2_31_i A.manifold` と置けます。連結性は仮定しません。

* `period_torus` は [式 (194)](PICARD_EXPONENTIAL.ja.md) の商を複素次元 h⁰˒¹ のコンパクト複素トーラスと同定します。Picard 群は大きな型に属するため、チャートは小さな型の商 H¹(𝒪)/Λ に構成し、加法同型 `formula_194` で Pic⁰ の点を表示します。`quotientHomeo` と `compact_picard` は Pic⁰ 自体の位相とコンパクト性を与えます。
* `actual_basis` は H¹(𝒪) の実基底の整数張りとして Λ を与えます。階数は 2h⁰˒¹ です。
* `unitary_class` は各元に対応するユニタリ平坦類の存在と一意性を示します。正則線束には `unitary_bundle` と `flat_presentation` を適用できます。仮定は整係数第一 Chern 類の消滅です。実係数では消える非零の捩れ類があり得るため、逆向きの主張を含めていません。

## 同型と格子の証明

`realEquiv_apply` に現れる写像は実定数の包含が H¹ に誘導する写像です。`turn_square` はこの写像とユニタリ係数の指数写像を芽で照合します。核の元の実数倍は、III.2.130 の単射性によりすべて整数周期の像に属します。この像は III.2.204 の有限被覆から可算なので、核は零です。`realParts` で第II章の定数層の比較に実部・虚部を通し、Dolbeault 比較と III.2.126 の b₁ = 2h⁰˒¹ を使うと全射性も従います。`independent` は異なる Kähler 計量から得た同型の一致です。

`full_integral_lattice` は III.2.204 の商距離と有界な持ち上げを使います。整数周期の像は可算かつ閉なので Baire の定理により離散です。有界な代表が存在することから実線型包が全空間となり、mathlib の `ZLattice` によって実基底を得ます。この証明には三角形分割や追加の外部入力を用いません。

## 商の正則構造

`compact` は基本領域の閉包から、`transition` は被覆の局所逆の差が局所定数になることから従います。`change_basis` は任意の複素基底で許容されるチャートが同じになることを保証します。`good_iff` で正則性を被覆空間に引き戻せます。`analytic_add` と `analytic_neg` は局所座標における群演算の正則性です。
