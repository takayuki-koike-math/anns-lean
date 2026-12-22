# III.2.99、式 (173)　Lelong–Poincaré の公式

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。旧入力なしで利用するには `theorem_2_99_direct` を使えます。

`import ANNS.ChapterIII.LelongPoincare` で使える。主な名前空間は
`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong`。
ANNS v1.2 pp.454–455 の f は構造層の大域切断である。`Regular f` はどの連結成分でも恒等的に 0 でないという仮定。
`Principal.regular_section` で茎での条件に移し、III.2.59 の Weil 因子 `div h f hf` をそのまま使う。

- `theorem_2_99` は `∃! T, Formula h a C K f hf T`。この旧版は積分カレントの存在に `DesingularizationInput` を要求します。 同じ一意存在を `theorem_2_99_direct` が解消入力なしで与えます。テスト空間を選ぶ場合は [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) の `theorem_2_99_standard` を使ってください。
- `of_divisor` は III.2.98 の積分カレントが既にあるときに使う。既存の積分カレントへの適用、式 (173)、局所係数の存在と一意性に解消の存在定理は不要。
  `of_sources` は重複度が非零の素因子ごとの滑らかな固有改変を使う。`of_smooth` と `of_small` はそれぞれその全てが滑らかな場合と周囲次元が 1 以下の場合で、解消を仮定しない。
- `Formula.divisor`、`.closed`、`.positive` は実多様体上のコンパクト台テスト形式への作用。`.log` はチャートごとの局所可積分性と多重劣調和代表。`.chart` は全てのチャートでの係数との照合。
  `Formula.coefficients` はこの照合が ddᶜ との等号と同値であることを述べる。`formula_173` で ddᶜ と i∂∂̄/(2π) の両方の等式を取り出せる。

## 係数と積分の対応

`Matches` には右辺の対数も f も現れない。I.8 と III.2.98 のテスト形式と III.1.5 の複素外積テストの作用を比較する。
任意の複素線型分解 β と複素数値の滑らかなコンパクト台テスト φ について、射影 L に対応する
φ·2⁻⁽ⁿ⁻¹⁾ test(L) を実形式としてチャートの外で 0 に延長する。`Source.horizontal_exists` がその存在を保証する。
III.1.5 の標準体積は実体積の 2ⁿ 倍なので、この実形式への値は `rowAction` の 2 倍となる。
`factor_det` は実座標と複素座標での体積の倍率を照合する。`projection_minor` は III.1 の余因子公式から従う。
`Matches.unique` は全ての非零方向が現れることと偏極から、双次数 (1,1) の外積テンソルそのものの等号を導く。
n = 0 では方向も素因子もなく、係数行列は空である。

## 証明

1. `log_rep` は III.2.89 の一関数の場合と III.2.82 の局所可積分性を使う。零点での実数値代表は 0、多重劣調和代表は −∞。
2. `Slicing.area` は等次元の面積公式を可算個の単射なシートに分けて証明する。臨界値を除き、各ファイバー上で絶対収束する和を得る。
   `IsDivisorIntegral.slices` はこれを III.2.98 に適用する。
3. `ordinary_slices` で全ての非零成分について同時に、ほとんど全ての平行直線上で正則な横断交点だけが現れることを示す。
   `Ordinary.order` は茎の座標同型を用いて、各交点の一変数の零点位数と因子の重複度を照合する。
   `slice_integral` はこの重複度を保ってファイバー和を一変数の Dirac 和に直す。
4. `Slicing.line_log` は I.9 の式 (58) を連結でない直線切片にも適用する。`lap_slice`、`projection_log`、`ddc_matches` で係数 4、π、体積の倍率を照合する。
   原文では滑らかな点で比較した後に特異集合上の差を除く。ここでは各方向について零測度の例外値を除いて積分を計算し、方向ごとの恒等式を偏極する。
   このため結論は特異点を含むチャート全体で成立する。

## 依存関係

一般の零因子を作る `Principal.admissible` は III.2.45 の局所有限な既約成分分解を使う。
ここから固定版 Oka の証明済み定理 `Oka.Stein.IsStein.cartan` を参照する。これは追加公理ではない。
`log_rep`、`Ordinary.order`、`rowAction_matrix`、`Matches.unique` と面積公式はこの経路を使わない。
同じ番号の定理を参照するときは、宣言名の末尾に `_direct` または `_standard` があるかも確認してください。
