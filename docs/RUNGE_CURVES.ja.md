# III.2.179　極を指定した Runge 近似

[切断を渡す用例](../Examples/RungeCurves.lean) ・ [証明の依存検査](../Verification/RungeCurvesAudit.lean) ・ [因子補集合の計量](OHSAWA_LEFSCHETZ.ja.md)

```lean
import ANNS.ChapterIII.RungeCurves
open ANNS.ChapterIII.CurveRunge
#check proposition_2_179
#check meromorphic_sequence
#check sublevel_sections
#check dense_limit
#check poles_iff
```

## 利用法

コンパクト連結 Riemann 面のアトラスを A、純次元 1 の証明を b とします。非零有効 Weil 因子 D に対し、hD が有効性、hd が非零性、hp が [D] の指定された計量 h の曲率の正値性です。正の計量の存在自体も `positive_metric b hD hd` で得られます。

* `sublevel b hD hp c` は Ω = X ∖ Supp D で −log |σ_D|²_h < c となる開集合です。`sublevel_sections b hD hp hd u` にこの開集合の正則切断 u を渡すと、全コンパクト集合で同時に一様収束する列が得られます。空の劣準位集合も扱えます。
* `meromorphic_sequence` は X 上の有理型関数列、Ω 上の正則切断列、および両者が制限で一致する証明を返します。`PolesIn` は零関数、または主因子の係数が負となる点が指定された集合に属する関数です。
* `Limit hD` は Γ(X,O(μD)) の加法群としての直極限です。遷移写像 `increase` で有理型関数は変わりません。`meromorphic_injective` と `poles_iff` によりその像を正確に同定します。`bounded_multiple` は主因子の有限個の非零係数から共通の上界 μ を選びます。
* `restriction hD` はこの直極限から Ω の正則切断への単射です。`compactOpenTopology` は連続関数空間から誘導したコンパクト開位相で、`dense_limit` と `dense_sublevel` は Ω および各劣準位集合における稠密性です。

## 原文との対応

ANNS v1.2, pp. 518–519。本文の重み付き L² 評価は経由せず、指定された h のまま対数の Levi 形式を計算し、厳密な排出関数の劣準位集合から Ω への近似を適用します。次に III.2.177 の補間を (2g+1)D に適用し、先頭に標準切断を加えた射影埋め込みのアフィン部分に Ω を移します。Oka の `Cartan.entire_extension_of_germs` と III.1.23 の多重級数を用い、座標の多項式で近似します。各座標が標準切断で割った切断に一致することは `read_eq` が保証します。III.2.65 の局所条件により和と積の極の上界を保ちます。

近似の存在と極の位置が結論です。固定次数に対する収束率を仮定したり、本文の中間評価を別に主張したりしていません。
