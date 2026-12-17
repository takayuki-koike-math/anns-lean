# 正則接束と Hermite 計量

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 の pp.399–401、式 (139)、Remark III.2.6、式 (140) に対応します。[実行できる利用例](../Examples/HermitianManifolds.lean) と [依存検査](../Verification/HermitianManifoldsAudit.lean) があります。名前空間は `ANNS.ChapterIII.ComplexGeometry` です。

## 接空間と束の全空間

純次元を表す `h : A.Pure n` から、`h.charted` と実および複素の多様体構造を取ります。局所環付き空間から始める場合は [III.2.1 の対応](COMPLEX_MANIFOLDS.ja.md) でアトラスを選べます。

- `h.complexStructure` は実接空間上の J です。二乗が −id になることと、束写像の滑らかさは `h.J_square` と `h.smooth_J` です。
- `h.formula_139` は ℂ ⊗[ℝ] TₓX 上の J の基底拡大で固有値 ±i の空間が直和をなし、それぞれ複素次元 n であることを示します。スカラーを左に置く順序は Lean の `baseChange` に合わせました。
- `h.tangent10` は複素接空間と i 固有空間を同一視します。`h.tangent10_natural` で実微分の複素化と複素微分の可換性を確認できます。実接空間と固有空間の交わりについては `Complexification.real_intersection` があります。
- `Tangent.atlas h` は mathlib の接束全体の位相で構成した正則アトラスです。`Tangent.change` で遷移写像を計算し、`Tangent.vector_field_iff` でベクトル場の正則性を各係数に帰着します。

## 基本形式を使う

`Fundamental.remark_2_6 h` は `Metric h ≃ PositiveForm h` です。各点の枠で記録された計量は正定値行列、形式は外積代数の元です。計量は任意の正則座標で成分ごとの滑らかさを課し、形式はすべての複素線形汎関数で評価して滑らかさを課しています。型 (1,1)、実性と正値性から行列を復元する過程には `positive_iff` と `smooth_iff` を使います。

`a : Metric h` に対して `a.form` は基本形式です。`formula_140` は任意の枠での成分表示と実ベクトルに作用する交代形式を両方返します。`a.recover` は ∂/∂z の基底で ω(v, v̄′) に −i を掛けて計量を復元します。III.1.1 の同一視で生じる 2 を `wirtinger` で補正しています。`a.realPair_eq` は実接ベクトルで g(u,v) = ω(u,Jv) を与えます。`a.volume_in_frame` は任意の正則座標における体積公式で、dω の仮定はありません。

## 閉性と座標の選択

`a.closed_iff` で任意の一つのチャートによる閉性判定を使えます。`a.unit_chart` は点で計量を単位行列にする正則座標、`a.normal_iff` はその点での閉性と二次の誤差をもつ式 (129) の同値です。座標の存在には極大アトラスへの所属も含みます。誤差の比較関数は座標の絶対値の二乗和です。複素曲線では `a.kahler_curve` が使えます。実次元が 2 以下では 3 次交代形式が消えるためです。

この項目では正の実 (1,1) 形式とその外微分を扱っています。p.400 に挙げられた一般の双次数の形式とカレントの層の大域的な比較は別の課題です。
