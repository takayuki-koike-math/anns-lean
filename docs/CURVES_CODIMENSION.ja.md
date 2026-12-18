# 節点三次曲線、局所次元の例と余次元

ANNS v1.2 pp.427–429。[利用例](../Examples/CurvesAndCodimension.lean) は `ANNS.ChapterIII.CurvesAndCodimension` を読み込む。III.2.48 は [正則部分と大域既約成分](GLOBAL_GEOMETRY.ja.md) を参照。

## III.2.47

`ANNS.ChapterIII.ComplexGeometry.NodalCubic` の `example_2_47` が幾何学的な結論、`parametrization` がパラメータ表示の入口。射影空間には mathlib の `Projectivization` と III.2.3 の複素アトラスを使う。

- `curve` は Y²Z = X²(X+Z) の零点集合。`cubic_smul`、`mem_mk`、`analytic` は次数 3 の斉次性とチャートごとの正則な方程式を与える。`J` は消滅イデアル、`J.object` は対応する被約閉部分空間。
- `nu` は [s : t] を [t(s²−t²) : s(s²−t²) : t³] に送る。`nonzero` は同時消滅しないこと、`nu_param` はアフィン表示、`nu_infinity` と `infinity_unique` は無限遠点の記述。`mapToCurve` は構造層まで含む曲線への射。`finite` と `onto` が固有性、有限ファイバー、全射性を与える。
- `fibre_node` は節点の逆像が [1 : 1] と [−1 : 1] の二点、`fibre_other` は他のファイバーが一点であることを示す。逆写像は [Y : X]。`inverse_plane` で y/x と一致し、`inverse_regular` が無限遠点も含む正則性を保証する。`smooth_off` は節点以外でこの逆写像から正則なレトラクションを作る。
- `global_irreducible` は連結な射影直線の既約性と正則像の既約性を使う。本文で扱う二つの閉解析的部分集合の逆像が同時に真の部分集合にはならないことはこの一般補題から従う。
- `root_exists` は 1 での二乗写像に局所逆写像定理を適用し h(0) = 1、h(x)² = 1 + x を満たす芽を構成する。`factors` は本文の因数分解。`tangent` は y = c x h(x) の傾きを c と計算する。`germ_le` により傾きの異なる枝は互いに他方に含まれない。
- `exact_branches` と `all_dimension` は曲線の局所環に対応する二つの芽を特定して各次元が 1 であることを示す。`singular_iff` は特異点が節点だけであること、`pure` は III.2.46 による純次元性。一般の正規化定理は使わない。

## III.2.49–50

以下は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` 内の名前である。

- `Dimension.example_2_49` は点・二重点・二重直線・座標軸の交差・平面と横断直線の和を扱う。`Dimension.double_line` では直線の各点で横断座標の像 w が非零で二乗すると零になる。`Dimension.ThickLine` ではさらに w の任意の正べきで定義した空間が純 1 次元で、被約化が同じ直線と同型であることを示す。
- `Branches.Two` は二つの互いに含まれない既約な芽が全体を覆う場合に使える。`Two.of_trace` は周囲で計算した枝を閉部分空間に移す。`Two.dimension` が式 (159) による二枝の次元の最大値を与える。`NodeBranches.crossing_dimension` は座標軸の交差、`Dimension.Mixed.components_vertex` は次元の異なる二枝への適用。`Dimension.Mixed.line_limit` は直線に沿う極限と局所次元の跳びを表す。
- `ComplexCurve` と `ComplexSurface` は非空な純次元の複素空間。III.2.4 の多様体の用語とは `nonsingular_curve`、`nonsingular_surface`、`remark_2_50` で照合する。`double_curve`、`crossing_curve`、`cubic_curve` はそれぞれ非被約既約、被約可約、被約既約で特異な曲線。

## III.2.51

`Codimension.formula_162` は局所余次元を自然数の差で定義し、部分集合の芽の次元を足すともとの次元に戻ることまで示す。点は集合に属するものとする。`codim` は各点の余次元の下限を ℕ∞ に取り、非空なら `attained` が最小値を与える。空集合での下限は ⊤。純余次元は本文どおり全点で判定する。

`support_dimension` と `closed_formula` は非被約な閉部分空間について台の芽の次元とその局所環の次元を照合する。`pure_iff_branches` は周囲の次元が一定のとき局所枝の次元による判定を与える。`mixed_codim` と `mixed_not_hypersurface` は全体の余次元が 1 でも直線上の原点以外では余次元が 2 となる例。`singular_hypersurface` は座標軸の交差が特異点をもつ超曲面であることを示す。

[公理・依存検査](../Verification/CurvesAndCodimensionAudit.lean) では主要な構成と証明の参照先を確認する。これらの例のために追加した公理や文献定理の仮定はない。
