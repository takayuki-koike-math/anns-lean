# III.2.72　自然数順の大域的な解消塔への反例

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.NaturalTowerCounterexample
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
#check NaturalTower.Sheets.entire_exists
#check NaturalTower.Sheets.counterexample
#check NaturalTower.Sheets.not_desingularizationInput
#check Marked.Samuel.compact_singular_resolution
```

## 原文と形式化の範囲

ANNS v1.2 p.442 の注意 III.2.72 は、一般の被約複素空間に対して、正則部分の上で同型となる非特異空間からの固有改変を述べます。各相対コンパクト開集合の上で非自明な段が有限個となる局所有限な構成を求めています。全空間で全段を一つの自然数列に並べる条件は原文には明記されていません。 この局所有限性を満たす[順序付きの解消](RESOLUTION.ja.md)は任意の被約複素空間で得られます。

旧入力 `Resolution.DesingularizationInput` は、すべての被約複素空間に対して全空間で自然数順の `Tower` を要求します。[反例](../ANNS/ChapterIII/NaturalCounterexample.lean)はこの入力の否定を証明します。同じ曲面でも、[第一の塔の極限から第二の塔を始める](LOCAL_RESOLUTION_SERIES.ja.md)と、非特異空間からの局所有限な固有改変が得られます。[特異集合コンパクトの場合](SAMUEL_COMPACT_RESOLUTION.ja.md)は有限解消が証明されています。

## 構成

既存の `Oka.Grauert.GlobalZeros.taylor_orders` で 0, 1, 2, … における零点位数がそれぞれ 0, 1, 2, … となる整関数 φ を選びます。三次元アフィン空間で z=0 と z=y²−xφ(x)² の二枚のグラフの被約な和をとります。正整数の列に沿って増大する接触次数を利用します。[二枝にまたがる試験](../ANNS/ChapterIII/NaturalExpansionArcs.lean)と[その長さの評価](../ANNS/ChapterIII/NaturalMultiplicity.lean)により、[自然数列に対する必要条件](NATURAL_TRIAL_OBSTRUCTION.ja.md)に矛盾します。

## 利用する定理の選び方

`DesingularizationInput` を前提とする古い含意は、前提を与えることができません。実際の解消や積分を得る用途には下表の入口が使えます。式 (203) の分割条件には、純次元のコンパクト Hausdorff 複素多様体について [`IntersectionCup.triangulable_of_pure`](INTEGRAL_INTERSECTION_NUMBERS.ja.md) を使えます。各定理の他の仮定は定理型を参照してください。

| 番号 | `ANNS.ChapterIII.` に続く定理名 |
|---|---|
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization.theorem_2_72_ordered` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.compact_singular_resolution` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.counterexample` |
| III.2.96 | `ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_direct` |
| III.2.96 | `RegularIntegration.theorem_2_96` |
| III.2.98 | `ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_direct` |
| III.2.99 | `ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_standard` |
| III.2.103 | `SiuLevels.theorem_2_103_direct` |
| III.2.139 | `ComplexGeometry.DivisorMetric.lemma_2_139_direct` |
| III.2.142 | `ComplexGeometry.AnalyticGeometry.Intersection.formula_198` |
| III.2.144 | `ComplexGeometry.AnalyticGeometry.Intersection.divisorPair_symm` |
| III.2.(172) | `ComplexGeometry.AnalyticGeometry.Integration.Source.formula_172` |
| III.2.(203) | `IntersectionCup.pairing_ordinary` |
| III.2.(204) | `ComplexGeometry.CurveMass.OnSubset.unique_intersection` |

[全体の依存検査](../Verification/NaturalInputAudit.lean)は型と証明を再帰的にたどり、強い入力の定義に到達する宣言を列挙します。否定の主張自身もその型に当該入力が現れます。個別の[証明と公理の検査](../Verification/NaturalTowerCounterexampleAudit.lean)では、反例の存在を述べる `counterexample` が旧入力を使わず、上記の整関数の存在から導かれることも確認します。[利用例](../Examples/NaturalTowerCounterexample.lean)。

## 旧入力を明示的な前提にする宣言

旧入力を前提とする宣言は下表の21件です。ほかに、`NaturalTower.Unbounded.no_input`、`NaturalTower.Sheets.no_input`、`NaturalTower.Sheets.not_desingularizationInput` の3件は、旧入力の否定を結論とするため型にその名が現れます。[検証記録](VERIFICATION.md)も参照してください。

番号検索では旧入力を必要としない結果を優先しています。次のコマンドで、特異集合がコンパクトな場合の定理と旧入力の否定を調べられます。

```sh
python3 scripts/lookup.py III.2.72 --lean --match compact_singular_resolution
python3 scripts/lookup.py III.2.72 --lean --match not_desingularizationInput
```

| 番号 | `ANNS.ChapterIII.` に続く旧経路の名前 |
|---|---|
| III.2.103 | `ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103` |
| III.2.103 | `ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_of_analyticity` |
| III.2.103 | `SiuLevels.theorem_2_103_general` |
| III.2.139 | `ComplexGeometry.DivisorMetric.general_existence` |
| III.2.142 | `ComplexGeometry.AnalyticGeometry.Intersection.exists_sources` |
| III.2.144 | `ComplexGeometry.AnalyticGeometry.Intersection.exists_resolver` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.necessary` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput.remark_2_72_compact` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput.resolve_singular` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.compact_space` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.finite_desingularization` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72_compact` |
| III.2.72 | `ComplexGeometry.AnalyticGeometry.Resolution.resolve_singular` |
| III.2.96 | `ComplexGeometry.AnalyticGeometry.Integration.source_of_resolution` |
| III.2.96 | `ComplexGeometry.AnalyticGeometry.Integration.standard_current` |
| III.2.96 | `ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96` |
| III.2.98 | `ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.family_exists` |
| III.2.98 | `ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98` |
| III.2.98 | `ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_hom` |
| III.2.99 | `ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99` |
