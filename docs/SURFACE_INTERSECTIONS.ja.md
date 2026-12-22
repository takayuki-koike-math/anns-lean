# 複素曲面上の交点数

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。交点数の対称性には `Intersection.divisorPair_symm` を使えます。

ANNS v1.2、pp.488–489、III.2.142–144。 `import ANNS.ChapterIII.SurfaceIntersections`。[最小の利用例](../Examples/SurfaceIntersections.lean) と [依存監査](../Verification/SurfaceIntersectionsAudit.lean) を同梱しています。以下の名前は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection` のものです。

## どの表示が使えるか

- `Curve R Z` は純 1 次元のコンパクトな解析集合です。各成分上で正則部を保つ固有解消を `Sources R Z` で指定します。`exists_sources` は旧入力を要求するため、解消を選ぶ用途には使えません。次数そのもの、交点の集合の有限性、解消による数値の一致を仮定しません。
- `number c h b r` は各成分での引き戻しの次数を加える Pic(X) →+ ℤ です。次数は [章末問題 III.2](CURVE_RIEMANN_ROCH.ja.md) の χ の差で計算できます。`number_c1` と `deformation_invariance` は第一 Chern 類への依存性と円柱上の連続変形に対する不変性です。後者は II.3 の `ContinuousAtlas.pullLines_homotopic` を使います。
- `formula_199` は各解消曲線上で [III.2.141](CURVE_DEGREE.ja.md) の向き付き三角形分割のデータを与え、引き戻した正規化曲率の実 de Rham 周期が整数の和と一致することを示します。`integral_actual` では各引き戻し束に別々の計量を選べます。
- (198) のカレント側では `trace` が III.2.97 の `along` を使います。`trace_cut` は切り取りによる評価、`trace_unique` は解消の変更、`trace_exact` はコンパクト台を仮定しない完全 2 形式の消滅、`trace_change` は代表元の変更を扱います。(198) のカレント積分は正規化上の次数の和と一致します。(199) の周期による表示には III.2.141 の向きのデータを指定します。[曲線の正規化と解消の比較](CURVE_RESOLUTION_COMPARISON.ja.md) で `number` の独立性を証明し、解消を選ばずに使える `curveDegree` と `divisorPair` を用意しました。

## 横断的な場合

`Transverse` は交点における両集合の滑らかさと、二つの消滅イデアルの像が m/m² を張る条件です。`Transverse.span` では Nakayama の補題を使います。滑らかな点を通る素因子はただ一つです。`ideal_weight` は有効因子のイデアルを被約イデアルの冪と同定し、`term_powers` が解消曲線上の極大イデアルの冪へ移します。

`proposition_2_143` は被約有効因子の場合に有限性と集合の濃度との一致を同時に返します。`weighted` では正の係数を重複度として数え、`disjoint_zero` は台が交わらない場合に使えます。交点数の計算に三角形分割は不要です。

## 符号付き因子

`Cycle R` はコンパクト台を持つ因子の加法群です。`Resolver R` はコンパクトな素因子に対する解消の選択です。`linePair` と `pair` は両変数の加法準同型で、第二引数の台をコンパクトとする場合は `pairRight` を使います。`pair_curve` と `cycle_support` は被約曲線との互換性、`cycleIntegral_divisor` は符号付きの曲率周期による表示です。

`signed_count` は両方の台がコンパクトで横断的な場合の二重和です。`transverse_symmetry` と `transverse_independent` では解消を別々に選べます。両方の台がコンパクトなら `Intersection.divisorPair_symm` により、共通成分や接触がある場合にも対称性が得られます。
