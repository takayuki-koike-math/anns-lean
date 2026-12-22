# コンパクト台の Chern 類と高次元の交点数

ANNS v1.2 pp. 490–491。補題 III.2.146 と式 (200)–(204) を扱います。[用例](../Examples/CompactDivisorPairing.lean) と [依存検査](../Verification/CompactDivisorPairingAudit.lean) からも参照できます。

```lean
import ANNS.ChapterIII.CompactDivisorPairing
open ANNS.ChapterIII.ComplexGeometry
open DivisorMetric DivisorMetric.CompactSupport
#check lemma_2_146
#check formula_200
#check Adapted.to_realC1
#check formula_201
#check ChernProduct.Trace.tensor_slot
```

## III.2.146 の計量と式 (200)

* `adapted_exists` はコンパクト台の符号付き Weil 因子 D を受け取ります。正部と負部の切断の商で定める代表元が台の外で正則かつ非零であることを示し、滑らかな切り取り関数で計量を修正します。長さの二乗が 1 になる開集合での曲率の消滅は `flat_off` です。
* `CurrentDR.Compact` は台を外れたすべての局所表示での消滅を使います。`SmoothH P k` と `DistH P k` は次数 **k+1** の商です。前者は実形式、後者は複素係数カレントです。分母はコンパクト台の原始形式から来る境界です。
* `formula_200` は実形式の類を `toCurrents` で送った像と、III.2.139 の内在的な因子カレントの類の一致を与えます。証明に用いる dᶜ log |σ_D|² もコンパクト台です。一般の比較同型の存在を入力せず、必要な像の等式を直接示します。`Adapted.independent` は滑らかな実形式の商での独立性を与えます。`Adapted.to_realC1` は台の条件を外し、III.2.22 の同型を通して II.3.86 の類と比較します。

## 式 (201) の積分

`CurrentDR.Pairing.pair` はコンパクト台カレントを任意の滑らかな形式に作用させます。座標ごとのテスト形式への持ち上げ、重なりにおける変数変換、台の近くで和が 1 になる有限分割から構成しました。`Weights.independent` と `pair_eq` が分割や台の選び方に関する独立性を示します。`stokes` は全次数で符号 (−1)^(k+1) を含みます。`pair_integral` が滑らかな実形式の場合の値を既存の `Hodge.integral` と照合し、座標での体積係数 2ⁿ を検証します。

`formula_201` の η は次数 2(n−1) の閉実形式です。コンパクトな台は不要です。積分の左辺では `intrinsicD` を使います。III.2.139 の `reads_intrinsic` はこれを局所的に重複度付きの積分カレントと照合しています。幾何学的な積分カレントそのものの存在に関する条件は [III.2.139 の索引](catalog.json) を参照してください。

## 対称性と加法性

`ChernProduct` は異なる束の曲率を同じ複体へ移し、`divisor_symmetry` で両方の台がコンパクトな場合の積分値の対称性を与えます。接触や共通成分を排除しません。`topNumber` は複素 n 次元で n 個の因子を受け取り、`divisorNumber` は第一因子 D のみコンパクト台として残り n−1 個の直線束を受け取ります。計量の選択による不変性と各変数でのテンソル積の法則は `Trace.metric_slot` と `Trace.tensor_slot` です。

(199) との照合は [曲線上の幾何学的交点数](CURVE_GEOMETRIC_INTERSECTION.ja.md)、(202)・(203) の整数係数カップ積と基本サイクルでの評価は [Picard 群の交点数](INTEGRAL_INTERSECTION_NUMBERS.ja.md) を参照してください。後者に使う滑らかな向き付き分割は、純次元のコンパクト Hausdorff 複素多様体について `IntersectionCup.triangulable_of_pure` で構成できます。
