# III.2.73　尖点の対数解消と式 (169)

ANNS v1.2 pp.442–444。入口は `import ANNS.ChapterIII.CuspBlowups`。
[利用例](../Examples/CuspBlowups.lean) と [依存検査](../Verification/CuspBlowupsAudit.lean)。
以下の定理は主に `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp` にある。
複数の点ブローアップの上で型を推論させるには、利用例の `PointBlowup.Center.separated` と `PointBlowup.Center.countable` の局所インスタンスを使う。

## 結論から使う

* `example_2_73` は `LogResolution idealF π₃`。対象は複素平面の主イデアル (y² − x³) である。
* `formula_169` は合成写像 π₃ に対する Weil 因子の等式 π₃⁎D₀ = C₃ + 2E₁ + 3E₂ + 6E₃。`pulled_ideal` がこの全変換と、同じ写像で拡大したイデアルの等式を結ぶ。
* `push_cusp`、`push_exceptional`、`push_composite` は (167) の適用。曲線を元に戻し、例外成分の像を因子として零にする。
* `snc` と `final_support` は、最終的な台が単純正規交叉であり元の尖点の逆像に一致することを示す。

## チャートと判定

`Surface.Panel` は像が複素平面全体である座標を持つ開部分を表す。III.2.15 のブローアップにこの座標を持ち上げて `first`、`second` を作る。`first_map`、`second_map` は (144) から得た射影式で、`overlap` は座標変換を与える。

| 段階 | F の引き戻し | 台で起こること |
|---|---|---|
| 1 | `uv` で u²(v² − u)、`st` で t²(1 − s³t) | `tangent_line` で接線が一致。`tangency_not_normal` で正規交叉を否定 |
| 2 | `ab` で a²b³(b − a)、`cd` で c³(cd² − 1) | `three_lines` で相異なる接線。`triple_not_normal` で正規交叉を否定 |
| 3 | `rt` で r⁶t³(t − 1)、`alpha_beta` で α²β⁶(1 − α) | `meet_zero`、`meet_one`、`meet_infty` と `different` で交点を分離 |

`Surface.surface_branches` は正規交叉であれば異なる二つの素因子が極大イデアルを生成し、第三の素因子が存在しないことを局所環で示す。最初の二段階での否定は、座標を変えても解消できないことを含む。
`normal₁` と `normal₂` はそれぞれの中心以外で正規交叉を確認し、`normal₃` は台の全点を扱う。
狭義変換の定義は中心の外の逆像の閉包であり、`c₁_uv`、`c₂_ab`、`first_chart`、`second_chart` が各方程式に結び付ける。

一般の特異点解消・主化の存在仮定を使わない。`coefficients` は局所環の消滅次数として 2, 3, 6 を計算し、Stein 上の定理 B に依存しない。大域的な素因子や狭義変換を使う箇所は III.2.45 経由で `Oka.Stein.IsStein.cartan` に到達する。
