# III.2.19 と式 (146)　接続を切断から束値形式へ延長する

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 p.411。[入口](../ANNS/ChapterIII/BundleConnections.lean)・[利用例](../Examples/BundleConnections.lean)・[依存検査](../Verification/BundleConnectionsAudit.lean)。

`A : Atlas X`、`E : HolBundle.Object A r`、`P := E.data`、`U : Opens X` とする。名前空間は `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation`。局所計算は `ANNS.ChapterIII.Bidegree.WithFrame.Connection` を開いて使う。

## 切断上の定義

`P.IsSmoothSection U` は U の点 x に元のファイバー Eₓ の元を対応させる関数について、どの局所表示にも滑らかな係数関数があるという条件。`P.smoothEquiv U` でそのような切断と III.2.17 の (0,0) 形式との全単射が得られ、各点での値は `smoothEquiv_eval` で特定できる。

`P.SectionConnection` は各開集合の切断から 1 形式への複素線形作用素で、制限と可換であり、滑らかな関数について通常の Leibniz 則を満たす。原文でいう微分作用素の局所性を開集合への制限で表した。局所表示だけで計算するときには `P.Connection` を使う。これは全ての局所切断に作用し、重なりでは**切断について**一致する族である。

`P.definition_2_19` はこの二つの記述の同値。片方向では各表示の係数列から表示の開集合全体に切断を復元し、作用素を適用して係数を読む。逆方向では次の変換則を使って局所作用素を貼り合わせる。

## 行列表示と延長

| 結論 | Lean |
|---|---|
| 基底切断の像から Γ を取り出し、任意の切断で du + Γu を得る | `Operator.local_formula`、`Operator.matrixEquiv` |
| 切断上の一致と dg + Γⱼg = gΓₖ の同値 | `agrees_iff` |
| 形式に延長しても一致 | `Gauge.operate`、`Connection.change` |
| 滑らかな逆行列・接続行列の変換 | `unit_matrix`、`Display.transition_unit`、`Connection.change_matrix` |
| 任意次数での積の微分則 | `Connection.graded_leibniz` |
| 行列の積を外積と組み合わせた局所式 | `Connection.formula_146` |
| 曲率の共役変換、関数倍との可換性 | `Connection.change_curvature`、`Connection.square_linear` |
| 大域的な End(E) 値 2 形式、その作用と制限 | `Connection.tensor`、`Connection.square`、`Connection.tensor_restrict` |

上の式で g は k の係数を j の係数に移す行列。右辺の Γₖ には明示的な座標変換の引き戻しが入る。局所の `Gauge` の計算では g に正則性を要求しない。大域的な `Display` は III.2.17 の正則枠を使うので、一般の滑らかな枠を含む新しいアトラスとの比較は含めていない。

`degree` は二重次数、`totalDegree` は p+q が一定の成分が張る部分空間。`Local` は滑らかな係数の環と外積代数のテンソル積で、行列積には実際の外積を使う。式 (146) は局所で d² = 0 と次数 1 の符号付き積の微分則から従う。全次数での作用の一致を用いて曲率の共役変換を導く。これらの証明に計量や正の階数を仮定しない。
