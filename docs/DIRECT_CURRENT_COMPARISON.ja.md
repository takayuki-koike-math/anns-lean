# III.2.96–103・139 と式 (204)　正則部分の積分を用いる直接構成

ANNS v1.2 pp.453–457、470–471、486–487、491。第197・198分冊までの変更を含みます。[用例](../Examples/DirectCurrentComparison.lean) と [依存検査](../Verification/DirectCurrentComparisonAudit.lean) を収録しました。

```lean
import ANNS.ChapterIII.DirectCurrentComparison
open ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration

#check theorem_2_96_direct
#check DivisorCurrent.remark_2_98_hom_direct
#check Lelong.theorem_2_99_standard
#check SiuLevels.theorem_2_103_direct
#check DivisorMetric.lemma_2_139_direct
#check CurveMass.OnSubset.unique_intersection
```

## 入口の選び方

| 番号 | 使用する宣言 | 結論と仮定 |
| --- | --- | --- |
| III.2.96 | `theorem_2_96_direct`、`isIntegral_iff_regular` | 純次元 p の閉解析集合で p ≤ n。式 (172) の積分カレントの一意存在。今の `IsIntegral` は正則部分上の表示を用いる。 |
| III.2.98 | `DivisorCurrent.remark_2_98_hom_direct` | 局所有限な和を通して符号付き Weil 因子群全体に加法的に延長する。 |
| III.2.99 | `Lelong.theorem_2_99_direct`、`Lelong.theorem_2_99_standard` | 正の純次元で各連結成分上で恒等的に零でない正則関数に対する式 (173)。後者ではテスト空間の選択も含めて存在を示す。 |
| III.2.103 | `SiuLevels.theorem_2_103_direct`、`SiuLevels.formula_175_direct` | 素因子のカレントを構成し、分解の一意存在と、指定したポテンシャル・分解に対する (175) の試験形式ごとの和を得る。 |
| III.2.139 | `DivisorMetric.lemma_2_139_direct`、`DivisorMetric.formula_195_direct` | 因子束の滑らかな計量を取り、正則部分の積分から得た因子カレントと曲率を比較する。 |
| (204) 直後 | `CurveMass.OnSubset.unique_intersection`、`tensor_direct` | 純 p 次元コンパクト解析集合で p ≤ n。切り取り、積分表示、計量の選択からの独立性と各因子での加法性。 |

## 固有モデルとの関係

[有限射影と体積評価](REGULAR_INTEGRATION.ja.md)、[正則部分上の Stokes](REGULAR_STOKES_THEOREM.ja.md)、[切片と素因子](REGULAR_WEIL_CURRENT.ja.md) を順に使用しています。上表の各経路に III.2.71 の主化、III.2.72 の解消、特異円板の存在入力が入らないことを依存検査で確認します。

別途 `Integration.Source` と源の純次元を与えた場合は `RegularIntegration.pure_downstairs` で像の次元を、`current_eq_regular` でカレントの一致を、`model_formula_iff` で源を使う計算式との同値を得ます。以前の `Source` を使う定理も利用できます。既存ファイルの更新履歴は [regular-integration-revisions.json](regular-integration-revisions.json) に記録しました。

## III.2.100 の適用範囲

正則写像による引き戻しや滑らかな部分多様体への制限と、特異な解析集合への制限を区別してください。特異な場合、`GlobalSingularWedge` の `AdmissibleAlong` は現段階では局所可積分性に加え、滑らかな固有モデルの存在も要求します。III.2.96 の直接構成だけでは特異ポテンシャルとの積の極限までは従いません。
