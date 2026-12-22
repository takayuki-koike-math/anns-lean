# III.2.134　対数極と乗数イデアル層の連接性

ANNS v1.2 pp.482–483。入口は `import ANNS.ChapterIII.NadelCoherence`。
[利用例](../Examples/NadelCoherence.lean) と [依存・公理の検査](../Verification/NadelCoherenceAudit.lean)。

## 座標版の役割

`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_chart` は正次元の単一座標近傍での条件付き定理である。返り値の `.1` は、乗数イデアル層が重み付き二乗積分の有限な大域正則関数で生成されること、`.2` はその連接性を表す。

* `g` は解を作り、カレントと比較するための完備 Kähler 計量。滑らかな多重劣調和消耗関数を与える。
* `G` は積分に使う基準計量。`BallData g G` は各点を原点とする有界な座標表示、G の行列式の上界、各次数での `PoleData` をまとめる。
* `PoleData` は自明直線束上の特異計量、曲率の連続な正下界、III.2.113 の `RegularizationInput`（[De1, Thm. 9.1, pp.504–505] に対応し、[大域正則化](METRIC_SMOOTH_APPROXIMATION.ja.md) で証明済み）、およびその局所重みと φ + (N + d) log |z|² + |z|² の概至る所での一致を要求する。N は Lean の n+1 である。ここでの log は実数値の代表で、原点での値は積分に影響しない。
* [一般版](NADEL_MANIFOLD.ja.md) の `ball_data` で上のデータを構成する。点を含む小球から多様体全体へ移り、特異 Hermitian 計量も扱う。

## 証明を追うには

1. `annular_data` が χG を最高次形式に移し、∂̄(χG) = G ∂̄χ と中心を避けるコンパクト台を証明する。`derivative_integrable` はこの台上で積分を評価する。
2. `HolBundle.Presentation.Hodge.solve_cutoff` が III.2.113 を適用する。`analytic_discrepancy` は完備計量でのグラフとカレントの比較、III.2.114 の次数零の正則性を使う。`readCanonical_finite` は (182) の行列式の相殺と体積の変換を用いる。
3. `corrects_of_113` と `approximate` が III.1.18(iv) と照合し、近似と局所環での最大イデアルのべきを結びつける。`order_of_integral` は (189) と III.2.63(ii) の付録解答の計算を利用する。
4. `of_all_jets` は I.5.15 を商加群に適用する。`DefiningIdeal.familyHull_coherent` は III.1.45 と同じ Oka の `Uniformity.hull_coherent` を一般の複素空間上で使う。この連接性の推移的な依存に固定版 Oka の Cartan 定理の証明が入る。求解の入力として Cartan の定理を受け取る箇所はない。
