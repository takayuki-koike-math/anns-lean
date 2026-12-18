# 正則部分と大域既約成分、局所次元

ANNS v1.2 pp.425–428。[利用例](../Examples/GlobalGeometry.lean) は `ANNS.ChapterIII.GlobalGeometry` を読み込む。以下は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` 内の名前である。

## III.2.44

`corollary_2_44` に複素多様体、解析的部分集合 A、点での既約性と任意の近傍を渡す。得られる小さい開近傍では A の正則部分が連結で A に稠密。`regular_neighbourhoods` で周囲が任意の複素空間の場合にも使える。`regular_avoiding` は指定した解析的部分集合が枝全体の芽を含まなければ、その集合を取り除いてよいことを示す。

- `SmoothLocus.At R A x n` は消滅イデアルから作った被約閉部分空間が x で n 次元の局所モデルをもつこと。`regularPart_iff` は次数を忘れて III.2.38 と照合する。
- `Euclidean.sheet_at` は III.2.43 の局所的なシートを正則なレトラクションの像にし、埋め込まれた部分多様体とその消滅イデアルによる商を `IsSubmanifold.closedIso` で比較する。`Euclidean.regular_slice` が連結稠密な部分を構成する。0 次元と周囲と同じ次元も含む。
- `Branches.openRing` と `Branches.closedRing` で開部分空間および閉部分空間と周囲との間で芽の環を比較する。既約性・次元と正則点の対応を経て `SmoothLocus.regular_basis` が任意の複素空間に移す。

## III.2.45

`Components.manifold_complement` は直前の事実。連結複素多様体における真の解析的部分集合は内点をもたず、補集合は稠密かつ連結である。

`Components.theorem_2_45` は非被約の場合も含む。被約化の正則部分 W をもとの位相空間に移した集合が `regularSet R`。連結成分の添字は `pieces R`、それぞれの閉包は `family R i`。各閉包と W の共通部分はもとの連結成分と一致する。`maximal_iff` は極大な既約解析的部分集合とこの添字との一対一対応を与える。

本文 [De4] Chapter II, Theorem (5.3) に沿って、各点の有限個の枝から他の枝を除いた連結稠密な部分を `branch_piece` で取り、その行き先を決める。`assigned_eq` が閉包の芽をその成分に割り当てた枝の合併として記述する。`finite_near` では点の近傍と交わる大域成分をこの有限個に絞り、`family_finite`、`family_cover` を得る。`Irreducible.member` には Oka の局所有限な合併に対する包含補題を使う。

## III.2.46 と III.2.48

- `Dimension.irreducible_iff_connected` が大域既約性と W の連結性を同一視する。`Dimension.corollary_2_46` で非空既約複素空間の純次元性、`Dimension.pure_iff_components` で指定した次元について全局所枝による必要十分条件を得る。各枝の次元を W で実現して式 (159) を使う。既約な解析的部分集合には `Components.Irreducible.pure`、`Components.Irreducible.constant` を使える。
- `Dimension.maximum_components` は各点を通る大域成分の有限性と、それらの次元の最大値が局所次元に等しいことを同時に与える。`Dimension.corollary_2_48` は式 (161)、mathlib の `UpperSemicontinuous`、任意の整数を閾値とする上位集合の閉性をまとめたもの。局所次元は`WithBot ℕ∞` で表し、その有限性を使って整数と比較する。

## Oka との対応と依存検査

`ReducedFunctions.functions` は被約な空間の実際の構造層の切断を連続関数として評価する。切断の一致を点ごとに検査できるのは冪零元が消えるため。`ReducedFunctions.analytic_iff` が解析的部分集合の定義を照合し、`ReducedFunctions.atlas` は商表示と開埋め込みから Oka のアトラスを作る。任意の空間では被約化を通す。

[公理・依存検査](../Verification/GlobalGeometryAudit.lean) では III.2.44–46・48 の本体が Oka の Cartan 定理を経由しないことも確認する。別途、任意の解析的部分集合の大域既約成分に対する `Components.locally_finite` と `Components.cover` も提供する。ここでは固定版の `Oka.Grauert.AnalyticSets` の同名定理を適用するため `Oka.Stein.IsStein.cartan` への依存がある。この経路も検査対象である。いずれも文献の主張を追加の公理として読み込む必要はない。
