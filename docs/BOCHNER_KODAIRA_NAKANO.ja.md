# III.2.106　Bochner–Kodaira–Nakano 恒等式

ANNS v1.2 pp.459–460。入口は `import ANNS.ChapterIII.BochnerKodairaNakano`。
[利用例](../Examples/BochnerKodairaNakano.lean) と [依存検査](../Verification/BochnerKodairaNakanoAudit.lean)。

## 定理を使う

`ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_106 g h hg p q` は、純次元の Kähler 多様体と正則 Hermite 束に対し、指定された (p,q) 型で作用素の等式とコンパクト台での積分評価を返す。`hg : g.Kahler` のみが III.2.105 に加わる計量条件。完備性は使わない。

| 番号 | 入口 | 内容 |
|---|---|---|
| (176) | `formula_176` | 混合次数での `box` と `boxPrime` の微分式 |
| (177) | `formula_177`、`typed_identity` | 任意の開集合上の作用素等式。台の仮定は不要 |
| (178) | `energy_identity`、`formula_178`、`estimate_real` | 一方の平方ノルムを落とす前の厳密な等式、複素数上の実順序による不等式、実部の積分による不等式 |
| (179) | `formula_179` | 本文と同じ順で四つの交換公式 |

`curvatureA_value` は `curvatureA` の値が各点の `fiberA` に一致することを示す。入力の微分は現れない。これに対し (178) は積分後の二次形式の比較であり、微分作用素の値を各点で比較してはいない。

## 証明の道筋

III.2.6 の正規座標と (98) により、Hodge 星と Λ の係数の一階微分が中心で消える。`Bidegree.FiberHodge.delta_operator` が滑らかな形式への積の微分を扱う。正則枠では ∂ₕ の接続項が (1,0) 形式の行列になる。各成分に `bracket_one_form` を適用すれば、束計量の一階微分を枠変換で消す操作を省ける。正規座標での等式は `normal_test` で大域化する。

残る二つの交換公式には ∗² の符号と `dual_bracket` を使う。(177) は (148) による曲率の作用を使った次数付き Jacobi 恒等式から得る。(178) の積分には III.2.105 で構成した体積と形式随伴を用いる。`l2Norm` は対角積分の実部の平方根で、ノルムとして使うのは可積分性を確保した範囲に限る。コンパクト台で使う積分の可積分性は `point_integrable` が与える。

新しい外部入力はない。極大分布微分の定義域に評価を延ばす段階は、次の III.2.107 以降に属する。
