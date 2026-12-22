# III.2.204　上田評価

ANNS v1.2 pp.549–551 と [U1, Lemma 4]、[KUeh3, Lemma 8.1] に対応します。`ANNS.ChapterIII.UedaEstimate` を import します。`ANNS.ChapterIII.UedaEstimate.Bundle` 以下の [利用例](../Examples/UedaEstimate.lean) は第II章の Čech 微分と式 (237) の符号も含めて検査します。

## 距離の選択

H¹(Y, ℝ) の線形座標を固定し、整数係数の像で割った商距離を恒等成分に入れます。異なる連結成分間の距離 D については `Cech.Larger` が条件です。`Cech.unitaryMetric`、`Cech.component_eq`、`Cech.compact_unitary` が距離、連結成分、コンパクト性を与えます。ユニタリ類は局所定数層の H¹ として扱います。III.2.130 から可逆層の Picard 類に対応するユニタリ類が一意に定まります。

## 評価の量化順序

`uniform_unique` はコンパクト連結 Hausdorff 複素多様体、開被覆、距離を固定して正の K を取ります。被覆上にユニタリ平坦な自明化を持つ任意の可逆層、その一意な類 c、任意の有界な一次コチェイン g と δs = g を満たす任意の s について、s の有界性と d(0,c) ‖s‖∞ ≤ K ‖g‖∞ が成立します。開被覆は無限でも構いません。`uniform` は対応する類を既に指定した場合、`estimate_exists` は座標と D も選ぶ場合に使えます。原文同様、任意のコサイクルに原始切断があるという結論は含みません。

第72–77・79分冊の対応は [Oka 接続の記録](OKA_CONNECTIONS.ja.md) にあります。
