# 式 (202)・(203)　Picard 群の交点数と特異コホモロジー

ANNS v1.2 pp.490–491。コンパクト Hausdorff 複素多様体のアトラス `A` が純次元であることを `b : A.Pure n` とします。式 (202)・(203) に必要な開被覆に従属する滑らかな向き付き有限分割は、[`triangulable_of_pure b`](../ANNS/ChapterIII/CupTriangulable.lean) で得られます。[従来の用例](../Examples/IntegralIntersectionNumbers.lean)の引数 `ht` にこの証明を渡してください。

```lean
import ANNS.ChapterIII.IntegralIntersectionNumbers
import ANNS.ChapterIII.CupTriangulable
import ANNS.ChapterIII.CupTriangulatedComparison

open ANNS.ChapterIII.IntersectionCup

#check triangulable_of_pure
#check pairing_ordinary
#check pairing_surface
#check pairing_ordinary_cells
#check formula_202_cells
#check formula_203_cells
```

例えば `L` が `n` 個の直線束の同型類の族なら、`pairing b (triangulable_of_pure b) L` が交点数です。整数係数のカップ積との比較には `pairing_ordinary b (triangulable_of_pure b) L` を使います。

**開被覆を指定する場合**　[`pairing_ordinary_cells b U hU`](../ANNS/ChapterIII/CupTriangulatedComparison.lean) は、開被覆 `U` と `hU : iSup U = ⊤` から、それに従属する分割を一つ選び、すべての `L` に対して同時に比較を与えます。曲率積分との比較を直接使うには、曲面なら `formula_202_cells`、任意次元なら `formula_203_cells` を選べます。

## 利用する宣言

表では `ht` を `triangulable_of_pure b` とします。直線束の同型類の加法はテンソル積です。

| 宣言 | 結論 |
|---|---|
| `pairing b ht` | n 個の `Picard.Classes A.object` から ℤ への多重線形写像。計量の指定は不要 |
| `pairing_perm b ht L σ` | 任意の置換 σ で同じ整数 |
| `pairing_curvature ht G f` | 数を ℂ に移すと、任意の Hermitian 計量を付けた直線束の正規化曲率の外積を積分した `topNumber G f` と一致 |
| `pairing_surface G ht v w` | 曲面上の (202)。因子で表されるという仮定は不要 |
| `pairing_ordinary b ht L` | 通常の整数係数特異コホモロジーでの `classProduct A L` を向き付き基本サイクルに評価する三角形分割が存在 |
| `formula_203_ordinary G h f R d he` | 十分細かい具体的な分割 R での等式。R が与えられれば ht は不要 |
| `formula_202_ordinary G h v w R d he` | 同じ等式を 2 因子のカップ積として表示 |

## 分割の条件と証明の範囲

`ht : Triangulable A (2*n)` は、任意の開被覆について、それに従属する滑らかな向き付き有限三角形分割を取れるという幾何学的条件です。使用するのは `OrientedCells` に列挙した性質だけです。閉単体上での面の一致、各単体の座標表示と滑らかさ、最高次単体の単射性、実ヤコビアンと向きの一致、内部の互いの素性と全体の被覆、同じ面が逆の符号で対になることを指定します。`Small` は各頂点で選んだ被覆要素が、その頂点をもつすべての単体の像を含むという条件です。この構成の対象は純次元のコンパクト Hausdorff 複素多様体です。[III.2.55](ASSUMPTIONS.ja.md#real-analytic-triangulation) で要求する指定された実解析的な零点集合への適合性や、一般の滑らかな多様体での存在は別の問題です。

`ChernData.family` は実際の直線束の遷移関数から対数と整数係数の Čech 2 コサイクルを取り、`ChernData.common_total` で全因子に共通の開被覆を作ります。したがって `pairing_ordinary` の利用に遷移関数や対数の入力は要りません。曲率積分の整数性、カップ積との一致、測度や周期の比較はいずれも分割の条件に含めていません。

## 証明の流れ

1. `cup` は両端で頂点を一つ共有する Alexander–Whitney 積です。交代面写像の Leibniz 則と境界への作用を証明し、コホモロジー上に降ろします。結合則と係数変更、面を保存する写像による引き戻しも示します。
2. `Diagram.chern_step` は局所接続形式と遷移関数の対数について Stokes を 2 回使います。対数の三重共通部分での差が整数コサイクルです。`Diagram.integral_class` は任意の因子数について、曲率の積の周期コサイクルと整数係数のカップ積の係数変更を照合します。
3. `OrientedCells.fundamental_integral` は計量による積分を符号付きの単体積分の和に直します。実部・虚部を対にした基底の係数 2ⁿ、変数変換の絶対ヤコビアン、符号、境界が零測度であることを計算します。
4. `OrientedCells.singularClosed` は面の相殺から通常の特異鎖の境界が零であることを導きます。`Edge.small_comparison` は II.3.81 の二重複体の次数 (0,2)、(1,1)、(2,0) を展開し、通常の特異コサイクルの引き戻しと、頂点の添字から読んだ Čech コサイクルの差を明示的な余境界にします。`ordinaryC1_pull` はこれを III.2.22 の `Picard.c1` に適用します。良い被覆を仮定する必要はありません。
5. `FaceMap.pull_topCup` と `OrientedCells.evaluate_pull` で通常の特異カップ積の評価に戻します。I.7.24 の添字の重複を許す神経で計算したい場合は、良い被覆についての `formula_203_picard` もあります。

本文が参照する [De4, Chap. IV, §8] の比較について、ここで証明した範囲はこれらの第一 Chern 類の積です。任意の de Rham 類の環同型や一般の向き付け可能な位相多様体の基本類の構成全体は主張していません。[依存検査](../Verification/IntegralIntersectionNumbersAudit.lean) も参照してください。

式 (204) に続く純次元コンパクト解析集合上の数値と各因子での加法性は [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) の `unique_intersection`、`tensor_direct` を参照してください。
