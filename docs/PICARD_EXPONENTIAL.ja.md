# III.2.137　正則指数完全列と Pic⁰

[利用例](../Examples/PicardExponential.lean) は `import ANNS.ChapterIII.PicardExponential` を使います。名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard` です。原文は ANNS v1.2 pp.485–486 です。

| 原文 | Lean | 対応する内容 |
|---|---|---|
| (192) | `formula_192` | 定数層 ℤ、構造層の加法群、単元層からなる短完全列 |
| (193) | `formula_193` | H¹(𝒪)、Pic、H²(ℤ) での完全性 |
| 定義 III.2.137 | `Pic0`、`definition_2_137` | 整係数第一 Chern 類の核 |
| (194) | `formula_194`、`formula_194_period` | Pic⁰ と H¹(𝒪) を整係数の像で割った商との加法同型 |
| 直線束の位相的自明性 | `mem_iff`、`ReducedLine.trivial_iff` | 連続な直線束の同型類が零であること |

## 冪零元を含む場合

`Graph z w` は一変数の正則関数の局所環からの局所準同型で座標を z に、exp(2πi⋅) を w に送れることです。[Mini-Exercise III.2.34](../ANNS/ChapterIII/CoordinateExt.lean) の有限 Taylor 展開と分離性で w の一意性を証明しました。商チャートへの持ち上げと開埋め込みによって局所切断を作り、芽での一意性によって貼り合わせます。和の公式は二つの芽を同時に持ち上げて証明しています。

`Graph.kernel` の証明では指数関数の差商が単元になるため、芽自身が整数の定数に一致します。単元に対しては、持ち上げた正則関数の値が零でないことから局所対数を取り、再び商を取ります。この範囲に被約性、コンパクト性、三角形分割は要りません。

## 第一 Chern 類の照合

`picIso` は II.3.104 と II.3.79 の次数 1 を使います。点の値を取る可換図式 `valueDiagram` と連結準同型の自然性から `c1_continuous` が II.3.86 との符号の一致を与えます。`ReducedLine.chart_value` は III.2.58 の階数 1 の遷移行列と連続な線束の遷移関数を照合し、`Manifold.c1_eq` は局所枠を細分して III.2.22 と III.2.131 の第一 Chern 類と一致させます。実係数に移したときに消える捩れ類もあるため、定義の核には整係数を使います。
