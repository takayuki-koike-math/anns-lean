# III.2.105　複素線形 Hodge 星と三つの随伴

ANNS v1.2 p.459 と Appendix pp.902–903。入口は `import ANNS.ChapterIII.FormalHodgeAdjoints`。
[利用例](../Examples/FormalHodgeAdjoints.lean) と [依存検査](../Verification/FormalHodgeAdjointsAudit.lean)。

## 使い方

`ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_105 g h` は、三つの随伴の定義条件をそれぞれ作用素の等式と同値にする。前二者は `Formal g h D B`、最後は `IsLambda g h B`。束係数は III.2.19–21 で用いた `P.MixedForm` と同じもので、遷移関数を伴う。二重次数を指定する場合は `anti_typed` と `hol_typed` で既存の `P.dbar` と `h.partialH` を使える。`antiDag_type`、`holDag_type` と次数 0 の消滅も用意した。

| 作用素 | 随伴 | Lean で使う証明 |
|---|---|---|
| ∂̄ | ∗∂ₕ∗ | `anti_formal` |
| ∂ₕ | ∗∂̄∗ | `hol_formal` |
| ω∧ | ∗⁻¹(ω∧)∗ | `lambda_adjoint`、`lambda_eq`、`lambda_iff` |

`starE g P U`、`holDag g P U` と `lowerE g P U` は束計量 h を引数に取らない。これは微分式についての主張で、閉作用素の定義域の h への依存については含意しない。

## 証明と規約

* `Bidegree.FiberHodge` で基底の補集合と複素位相を使い、∗u を左に置く規約から ∗² = (−1)^(p+q) を得る。`lambda_monomial` は p.903 の二重和を削除写像で表し、`Λ_omega` は Λω = n を示す。和の添字 r,s は Lean では 0 始まりで、二つの添字の平行移動は符号を変えない。
* 一般の基底での星は正定値行列の逆転置と行列式を通じて定まり、`metricHodge_pull` により貼り合わさる。`pair_star` が同じ型の形式についての規約、`pair_quotient` が混合次数での最高次成分を表す。
* `ComplexGeometry.HodgeVolume.dV` は各座標で密度 2^n det(g) を持つ一意な Borel 測度。式 (124) と座標変換則から構成し、空多様体も含める。局所有限性と非空開集合での正値性を示した。`Hodge.stokes_part` は I.8.19 の有限な 1 の分割により台を局所化し、mathlib の部分積分に帰着する。
* Appendix の次数の符号を星の二乗で表し、(147) と計量整合性を使って二つの Green 公式を得る。`l2` の積分恒等式では片方の形式がコンパクト台なら十分で、同時に可積分性も示す。コンパクト台の滑らかな試験形式で分離することから随伴は一意。

積分については Hausdorff、σ コンパクト、Borel 可測構造を仮定する。純次元 n の複素多様体上の滑らかな Hermite 計量で足り、Kähler 性も完備性も不要。新しい外部入力はない。L² 空間での極大分布微分と Hilbert 随伴は後続の別の問題である。
