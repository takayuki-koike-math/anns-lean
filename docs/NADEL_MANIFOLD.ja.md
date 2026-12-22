# III.2.134　一般の複素多様体上の Nadel の連接性定理

ANNS v1.2 の pp.482–483 に対応します。成分ごとの次元の違いを許します。利用には `ANNS.ChapterIII.NadelManifold` を import し、`ANNS.ChapterIII.ComplexGeometry.Multiplier` を開きます。最小の呼び出しは [利用例](../Examples/NadelManifold.lean) で検査しています。

| 求める結論 | Lean の宣言 |
| --- | --- |
| 任意の複素多様体の psh 関数 | `theorem_2_134` |
| 局所重みが psh ＋滑らかな特異 Hermitian 直線束 | `theorem_2_134_metric` |
| psh ＋滑らかな関数に対する一般化 | `coherent_of_psh_plus_smooth` |
| 純次元で III.2.133 の体積表示を使う場合 | `theorem_2_134_psh`、`theorem_2_134_singular` |
| 半正曲率の特異計量 | `coherent_of_semipositive` |
| 茎における局所積分の判定 | `intrinsic_at_germ`、`ofWeights_germ` |

## 定義と比較

`LocalMass` は座標 Lebesgue 測度に関する |f|² exp(−φ) の局所積分の有限性です。`localMass_iff` が任意の許容座標での同値を与えます。`LocallyEquivalentToPsh` は各点の近傍に同じ局所積分条件を与える psh 関数が存在するという性質です。重みの連接性はこの条件に含みません。`LocallyPshPlusSmooth.models` と `PshWeights.models` が本文の仮定からこの性質を導きます。

`intrinsic` はこの条件から得た茎のイデアルを用いて作る層です。`intrinsic_eq_ideal`、`intrinsic_eq_pshIdeal`、`ofWeights_eq_multiplier` が III.2.133 で導入した既存の層との等式を与えます。直線束の場合、各点で一つの局所枠を使い、座標上のほとんど至る所で重みを比較します。別の枠で積分条件を読めることも `ofWeights_germ` で示しています。

## 証明と依存先

1. `finite_isolated` と `finite_polar` で零次元の点と局所的に −∞ の場合を扱います。それ以外の正次元の点では、少し大きい連結開集合上で恒等的に −∞ でない重みを使います。点そのものが極でも構いません。
2. `pole_data_psh` は φ ＋ (N + m) log |z|² ＋ |z|² について III.2.82 の局所積分・カレントの特徴付けと畳み込みを使います。`square_bound` で恒等行列による下界を得て、`chart_regularization` で誤差が零の滑らかな計量列を作ります。`lower_of_monotone` は各座標で試験関数に対して優収束定理を適用し、特異計量にも曲率下界が残ることを示します。
3. `euclidean_kahler` と `complete_on_chart` が基準計量と完備 Kähler 計量を供給します。`determinant_one` は中心の平行移動に対する基準計量の行列式の値です。これで [座標版の証明](NADEL_COHERENCE.ja.md) の仮定がすべて満たされます。III.2.113 で明示した [De1, Thm. 9.1] 相当の入力はこの適用では局所的に証明されます。
4. `finite_of_open` で開埋め込みの茎同型に沿って有限個の生成元を戻し、III.2.5 の構造層の連接性と II.3.58 の有限生成条件を使います。無限個の大域切断の生成層については固定 Oka の `Uniformity.hull_coherent` に依存します。推移的に使われる Cartan の定理も証明済みの依存先に含め、検査で追跡しています。

`python3 scripts/lookup.py 2.134 --axioms` で索引と公理の検査用コードを生成できます。
