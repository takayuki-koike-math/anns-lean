# III.2.74　重複度を保つ二つの生成元

ANNS v1.2 p.444。入口は `import ANNS.ChapterIII.FatPointBlowups`。
[利用例](../Examples/FatPointBlowups.lean) と [依存検査](../Verification/FatPointBlowupsAudit.lean)。
`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint` を開く。

## 使い方

`example_2_74` の三つの結論は、原点の点ブローアップ P.down が I = (x,y²) の対数解消にならず、次の点ブローアップとの合成 π が対数解消になり、一方で √I に対しては P.down が既に対数解消になること。`weighted_divisor` は π による拡大イデアルを定める有効 Cartier 因子の一意性、対応する Weil 因子 E₁′ + 2E₂ と SNC を与える。

* `support_I` と `support_J` は I と J = (x,y) の台を原点と同定する。`radical_I` が √I = J を示す。`nonradical` では解析円板 x = 0 に制限し、y が I の茎に入らないことを用いる。
* `first_left` は (u)、`first_right` は (st,t²)、`first_product` は各茎で t(s,t) を与える。`first_principal_iff` が Q.origin だけを非単項点と同定する。補題 `Resolution.nonprincipal_pair` は任意の可換局所整域に適用できる。
* `second_left` は (a²b)、`second_right` は (b²)。これらと中心以外の単項性から `second_invertible` を導く。根基に対しては `reduced_left`、`reduced_right` と `reduced_invertible` を使う。
* `Resolution.invertible_of_principal_stalks` は複素多様体上で局所有限生成、台の補集合の稠密性と各茎の単項性から可逆性を導く。`Resolution.read_chart` は開埋め込みで制限したイデアルの生成元から大域的な素因子の係数を読み取る。

一般の主化や特異点解消の存在仮定は不要。非単項性と可逆性の証明は Stein 上の定理 B に依存しない。Weil 因子の成分やその台の SNC には III.2.45 経由の `Oka.Stein.IsStein.cartan` を使う。
