# 曲率の実積分と交点数

ANNS v1.2 pp. 487–491 の (196)–(204) と直後の解析集合上の積分を扱います。[用例](../Examples/CurveGeometricIntersection.lean) と [依存検査](../Verification/CurveGeometricIntersectionAudit.lean) を収録しています。

```lean
import ANNS.ChapterIII.CurveGeometricIntersection
open ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Intersection
#check Picard.Curve.proposition_2_141_integral
#check Picard.Curve.projective_integral_degree
#check formula_198
#check formula_199_actual
#check divisorPair_symm
#check CurveMass.formula_201_geometric
#check formula_202_cycle
#check CurveMass.formula_204_geometric
#check CurveMass.OnSubset.model
```

## どの値を用いるか

| 対象 | 定義と補題 | 仮定と値 |
|---|---|---|
| コンパクト連結 Riemann 面 | `CurveIndex.algebraicDegree`、`CurveMass.integral_chern` | 正則直線束の正規化曲率の実座標積分を整数で与えます。 |
| コンパクトな純 1 次元解析集合と直線束 | `integral198`、`integral198_eq`、`formula_198` | 曲面全体のコンパクト性は不要です。被約曲線の積分カレントを使います。 |
| 曲面上の符号付き因子 | `bundlePair`、`divisorPair` | 台がコンパクトな引数を先に置きます。両方の台がコンパクトなら `divisorPair_symm` が使えます。 |
| n 次元多様体の因子 | `CurveMass.geometric_cut`、`CurveMass.formula_204_geometric` | n > 0。第1因子の台がコンパクトで、他の n−1 個は直線束です。 |
| コンパクトな純 p 次元解析集合 | `CurveMass.OnSubset.evaluateOn` | p 個の曲率を掛けて積分します。`model`、`choices`、`first_chern` で表示・選択・類を比較します。 |

## 次数と曲線上の積分

* (196)–(197) では、0 次元モデルの一点の積分を計算し、主因子の局所表示から組み立てたカレントでも質量が 1 であることを示します。符号付き因子の位数和に移り、コンパクト曲線の全 Picard 類が因子で表せることを使います。正規化曲率の積分は χ(L) − χ(𝒪) と一致します。`integral_point_sum` は実際の点での和、`integral_riemann_roch` は次元による表示です。
* III.2.141 の全射と ℙ¹ での全単射・O(m) による分類に三角形分割の入力はありません。`formula_196_integral` では、向き付きの閉三角形分割を与えて点の符号を正規化すると積分が基本類による周期にも等しくなります。
* (198) では、全チャートにわたって曲率を実交代形式に組み立てます。III.2.97 の積分を定める密度は、滑らかなモデル上の実座標体積で測ると 2ᵖ 倍の係数です。コンパクト台で分割して積分し、III.2.98 の被約因子の作用を次数と照合します。`formula_198` は曲線の近くで 1 となる任意のカットオフに使えます。
* (199) では、正規化 III.2.167 によって各既約成分の滑らかなモデルを得ます。`formula_199_actual` は引き戻した曲率の大域積分、`formula_199_trace` は III.2.97 の各成分での積分、`formula_199_period` は三角形分割を指定したときの周期との一致です。共通成分を持つ場合も、符号付き和を扱う `signed_eval` が使えます。

## 因子と多重積

* (200) と (201) の内在的なカレントは [CompactDivisorPairing](COMPACT_DIVISOR_PAIRING.ja.md) を参照してください。`Integration.Lelong.LocalFormula.ReadsCurrent.full` は正負の局所化カレントと水平試験の一意性から全試験形式での公式を導きます。正負の局所方程式に同時に適合する分割を作り、幾何学的なカレントへの作用と照合します。`formula_201_geometric` は閉実形式を許します。
* 曲面では (201) の値が III.2.144 で定めた整数の交点数であることを示しました。両方の台がコンパクトなら接触・共通成分・任意の重複度を許して対称です。交点を個別に数える場合には III.2.143 の横断性を使います。
* (202) は一方の第一 Chern 類が因子の類である場合に `formula_202_cycle` を使えます。必要なのは類の等式です。任意の直線束と任意次元の (203) は [Picard 群の交点数](INTEGRAL_INTERSECTION_NUMBERS.ja.md) に進んでください。純次元のコンパクト Hausdorff 複素多様体上で `IntersectionCup.triangulable_of_pure` により滑らかな向き付き分割を構成し、整数係数の通常の特異カップ積の評価と照合します。
* (204) は [ChernProduct.divisorNumber](../ANNS/ChapterIII/ChernIntersectionProduct.lean) を、幾何学的カレントが与えられた場合の積分と同一視します。直後の純 p 次元コンパクト解析集合 Z 上の交点数は、[正則部分での積分](DIRECT_CURRENT_COMPARISON.ja.md)を用いる `CurveMass.OnSubset.unique_intersection` により第一 Chern 類だけで決まります。`tensor_direct` は各因子についての加法性を与えます。ここでの値は複素数で、整数性はこの定理の結論に含まれません。

## 入力の範囲

曲線の正規化は非コンパクトな場合にも使えます。III.2.96 は p = 1、III.2.98・99・139 は周囲の複素次元が 2 以下のとき、積分カレントの存在に一般の解消を必要としません。III.2.103 の曲面版は [上位集合の解析性](SIU_ANALYTICITY.ja.md) の証明と合わせて追加の仮定なしで使えます。高次元でも[正則部分上の積分と閉性](REGULAR_STOKES_THEOREM.ja.md)から[因子の積分カレント](REGULAR_WEIL_CURRENT.ja.md)を直接構成できます。積分比較自体はそのような大域的な解消定理を仮定しません。
