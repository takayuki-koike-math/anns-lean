# III.2.63　重み付きの局所二乗可積分性

ANNS v1.2 pp.435–436、Appendix p.901。入口は `import ANNS.ChapterIII.WeightedIntegrability`。
[利用例](../Examples/WeightedIntegrability.lean) と [依存検査](../Verification/WeightedIntegrabilityAudit.lean) を参照。
以下では `ANNS.ChapterIII.WeightedIntegral` を省略する。

## 二つの判定

- `mini_exercise_2_63_i` は多重円板上で、すべての j で軸の方程式 zⱼ の重複度が ⌊γⱼ⌋ 以上であることと同値。γⱼ = 0 も許した。積測度をそのまま使えるよう、領域を関数空間の開円板の直積で記述した。`germ` は同じ座標を EuclideanSpace に移す。III.2.62 の `Along.chart_exponent`、`VanishingOrder.normal_order` が各座標超平面に沿う次数・Taylor 展開との接続になる。
- `mini_exercise_2_63_ii` は EuclideanSpace の球上で、極大イデアルの冪への所属と同値。`threshold_max` は自然数の引き算で表した冪指数が max(0,⌊a⌋−n+1) になることを整数に移して示す。`ball_point_order` は点次数での同値である。
- 結論の `∀ᶠ r in 𝓝[>] (0 : ℝ)` は十分小さなすべての正の半径を表す。関数は原点での解析性だけを使うので領域の外での延長は任意。零の芽も含む。
- `density` は非負拡張実数値の被積分関数、`BoundedOff` は除外集合の外で実数値を取り対数項との差の絶対値が一様に有界であるという条件。各超平面または原点が零集合であることを用いる。原文の可測な重みを含み、非負の下積分の有限性の比較には重み自体の可測性を要求しない。

## Appendix との照合

多重円板では `single_power` が座標射影で積測度を押し出す。ちょうど k 乗を割った残りは超平面上で原点の任意の近くに非零点を持つ。その小近傍での下界と I.4.2 が必要性を与える。十分性では III.1.33 の一意分解により必要な冪を同時に除き、残りの有界性と mathlib の `Integrable.fintype_prod` を使う。角変数の級数全体の積分と和を交換せずに同じ係数判定 `product_series` を得た。

球では III.1.18 の式 (117) と単項式の球面積分を用い、任意の非零係数一つから球面平均の下界を取り出す。極座標分解と I.4.2 で必要性を得る。十分性には極大イデアルの冪から得られる一様な増大度評価 `growth_bound` を使う。`ball_series` は非零係数ごとの判定である。

`product_monomial` と `ball_monomial` は厳密な不等号で判定する。等号での発散を `product_endpoint`、`ball_endpoint` に分けた。利用例の z²w³ では球の境目が 2+3+2 = 7 となる。いずれも外部からの追加入力はない。
