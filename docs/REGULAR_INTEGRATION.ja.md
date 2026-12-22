# III.2.96・式 (172)　正則部分上の積分

ANNS v1.2 pp.453–454。入口は `import ANNS.ChapterIII.RegularIntegration`、名前空間は `ANNS.ChapterIII.RegularIntegration` です。[利用例](../Examples/RegularIntegration.lean) と [依存検査](../Verification/RegularIntegrationAudit.lean) を参照してください。

純 n 次元複素多様体の解析集合 A について、各点の局所次元を p とします。正則部分を `regularParam` で取り、`regular_pure` で次元を指定します。分割や試験形式を明示したいときには、次の入口を使えます。

| 用途 | 宣言 |
|---|---|
| 有限個の射影と局所的なファイバー数の一様評価 | `projections`、`control_at` |
| 半径 r の球での変動の上界 C r^(2p) | `Param.uniform_variation` |
| ノルムを積分した値の総和の有限性 | `Param.absolute_convergence` |
| 1 の分割の存在、分割からの独立性 | `Param.division_exists`、`Param.sum_independent` |
| 連続双対の元と (172) による計算 | `Param.current`、`Param.computes` |
| 双次数と半正値性 | `Param.current_type`、`Param.current_positive`、`Param.current_weak` |
| 台、有限測度による表示、零階の評価 | `Param.regular_support`、`Param.measure_coefficients`、`Param.order_zero` |

双次数と弱半正値な形式での非負性には p ≤ n を指定します。`regular_support` は正則部分上で零の試験形式への作用が零になるという意味です。測度係数の表示では、試験形式を一つ固定して滑らかな有界関数を掛けた作用を扱います。

第180–186分冊の 36 本を統合しました。局所射影で体積を評価し、局所有限な分割を使い、第 I 章の試験形式の位相で連続性を示します。[正則部分での Stokes](REGULAR_STOKES_THEOREM.ja.md) と [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) を合わせることで、一般次元での d 閉性と式 (172) の一意存在に III.2.72 の入力は不要です。
