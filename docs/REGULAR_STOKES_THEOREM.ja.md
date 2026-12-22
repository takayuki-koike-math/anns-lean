# III.2.96　任意次元での閉性と積分カレントの一意性

ANNS v1.2 pp.453–454、式 (172)。入口は `import ANNS.ChapterIII.RegularStokesTheorem` です。名前空間は `ANNS.ChapterIII.RegularIntegration` です。[利用例](../Examples/RegularStokesTheorem.lean) と [依存検査](../Verification/RegularStokesTheoremAudit.lean) から確認できます。

## 定理の使用

`theorem_2_96 h a C K ha hp hle` は、純 n 次元複素多様体上の純 p 次元閉解析集合 A と p ≤ n に対して `∃! T, IsRegularIntegral h a C K A p T` を返します。C と K は試験形式を定義する第 I 章の座標とコンパクト消尽です。p = 0 を含みます。

- カレント自体は `integral h a C K ha hp`、式 (172) の値と絶対収束は `integral_formula h a C K ha hp` です。
- `regular_integral h a C K ha hp hle` の各フィールドが閉性、双次数、半正値、弱正値形式への評価、測度係数、台の性質を与えます。
- `IsRegularIntegral.eq_integral` は他の構成と一致させるために使います。式 (172) だけで同じことを示すには `formula_iff` を使えます。

## 特異点での境界項

[正則部分上の積分](REGULAR_INTEGRATION.ja.md) に続く証明です。まず `Param.stokes_away` で特異部分から離れたコンパクト台を処理します。複素次元 p+1 の解析集合では、特異部分の実 (2p+1) 次元 Hausdorff 測度が零であることを `singular_null` が保証します。半径の (2p+1) 乗の総和を任意に小さくできる有限球被覆を選び、各球の切断関数の積を作ります。微分の評価には重なりの一様有界性を必要としません。

`Param.cutoff_integral` は切断による誤差を、球族に依存しない定数と半径のべき和の積で抑えます。`Removes.compact` でこれを試験形式の台全体に適用すると `Param.stokes`、したがって `Param.current_closed` となります。

Oka 受け渡し第187–192分冊を使用しました。`IsRegularIntegral` は正則部分で式 (172) を評価します。第198分冊で `Integration.IsIntegral` の定義を更新し、[正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) では両者の同値を証明しました。原文の主張の証明では III.2.71・72 を使用していません。
