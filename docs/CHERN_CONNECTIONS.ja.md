# III.2.20　Chern 接続と曲率

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 pp.411–412 の式 (147)・(148) を扱う。`import ANNS.ChapterIII.ChernConnections` で使用できる。小さい呼び出し例は [Examples/ChernConnections.lean](../Examples/ChernConnections.lean) にある。

## 何を入力にするか

`E : HolBundle.Object A r` に対し `P := E.data` と置く。計量 `h : P.Metric` は各点のファイバー上の正定値 Hermite 形式で、第 1 引数を線形とする。すべての正則局所枠で成分に滑らかさを課す。逆行列や接続の変換則を入力する必要はない。階数 0 も含む。

- `P.metric_exists` は Hausdorff かつパラコンパクトな底空間で滑らかな計量の存在を示す。`P.metric_exists_countable` は Hausdorff かつ第 2 可算の場合を扱う。I.7.34 の滑らかな場合に当たる。
- `h.proposition_2_20` は `h.Compatible B ∧ B.HasDbar` を満たす接続の一意存在を与える。切断上の Leibniz 作用素で述べた版は `h.on_sections` で、III.2.19 の同値を使う。
- `h.connection` がその接続である。`h.compatible_iff` は切断上の微分則と行列方程式の同値、`h.graded` は任意次数での符号付き微分則を与える。`Connection.hasDbar_iff` は (145) による条件と接続行列が (1,0) 型であることを結ぶ。

計量の存在証明では mathlib の `PartitionOfUnity.exists_isSubordinate` で局所有限な開集合族を作る。各座標で `IsOpen.exists_contDiff_support_eq` を適用し、開集合をそのまま非零集合とする滑らかな非負関数を得る。台の閉包が枠の定義域に入るため零延長は滑らかである。標準 Hermite 形式の加重和は各点の近傍で有限和になり、各点で正の重みが少なくとも一つある。次元を全成分で揃える必要はない。

## 行列と符号

原文の H は `h.gram a` である。切断の係数を列に取るので、式 (147) で使う複素共役行列は `h.M a` であり、H の転置に等しい。`h.M_bar` と `h.frame_pair` がこの規約を明示する。曲率の変換には、共役転置で微分形式の順序を逆にしたときの符号も入る。

| ANNS | 検索する名前 |
| --- | --- |
| M′ = G† M G と接続の変換 | `M_change`, `gauge`, `chern_gauge` |
| (147) Γₕ = M⁻¹∂M、Dₕu = du + Γₕ∧u | `formula_147_matrix`, `formula_147_D` |
| ∂ₕu = M⁻¹∂(Mu)、Dₕ = ∂ₕ + ∂̄ | `formula_147`, `decomposition` |
| (148) ∂ₕ² = 0、Θₕ = ∂̄Γₕ、Dₕ²u = Θₕ∧u | `partial_square`, `formula_148`, `theta_type`, `square`, `mixed` |
| Θₕ† M + M Θₕ = 0 | `skew` |
| iΘₕ の Hermite 性と表示の独立性 | `atFiber_hermitian`, `atFiber_overlap` |
| 純次元の場合の実接空間での表示 | `onTangent`, `tangent_hermitian`, `tangent_in_display` |

`h.Θ U` は大域的な End(E) 値 2 形式である。実ベクトルに適用する `h.atFiber` と `h.onTangent` は i を掛けた方を返す。純次元の仮定は mathlib の固定モデルによる `TangentSpace` との比較で使用する。

[公理と依存経路の検査](../Verification/ChernConnectionsAudit.lean) · [直線束の場合](LINE_CURVATURE.ja.md)
