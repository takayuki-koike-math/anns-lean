# III.2.109　標準束の密度と曲率固有値の評価

ANNS v1.2 p.462、Appendix p.903。入口は `import ANNS.ChapterIII.LineCurvatureSpectrum`。
[利用例](../Examples/LineCurvatureSpectrum.lean) と [依存検査](../Verification/LineCurvatureSpectrumAudit.lean)。

主な宣言は `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge` にある。純次元を `n`、底計量を `g`、束の計量を `h` とする。

| 番号 | 宣言 | 内容 |
|---|---|---|
| (182) | `formula_182`、`top_metric_independent` | 一般階数の (n,0) 型で、体積形式とノルムの積が底計量によらない。正則性は不要 |
| (182) | `formula_182_line`、`formula_182_current` | 直線束の局所重みでの式と、局所 L² 係数のときの局所可積分な密度の等式 |
| III.2.109 | `eigenvalue_chart`、`continuous_eigenvalue` | 曲率行列を底計量に関して同時対角化し、重複度を保った昇順の固有値を大域的に定義する |
| (183) | `mini_2_109`、`formula_183`、`nakano_monomial` | 各点の対角化余標構ですべての単項式に作用させる。直線束の枠の長さと単項式の係数は任意 |
| (184) | `top_bounds`、`top_positive`、`formula_184` | 正則最高次数で最小 q 個の固有値の和を下界とし、正曲率で q が正のときには III.2.108 の実際の逆作用素を評価する |

## 証明の要点

`Bidegree.FiberHodge` の `count_slot` と `occupation` は、Appendix の外積・内部積の交換関係と「その添字を含む」という射影を実装している。`chargeOf_top` で正則側の寄与が打ち消し合うため、反正則側だけで下界が決まる。`top_bounds` 自体は曲率の正値性を仮定しない。

`continuous_eigenvalue` は章末問題 I.2 の `ANNS.ChapterI.exercise_2` の順序を反転して用いる。異なる局所表示で特性多項式が一致することを示した上で固有値を貼り合わせる。固有値が交差しても対角化余標構の連続な選択を必要としない。`continuous_gammaSum` と `gammaSum_positive` が積分評価で使う係数を与える。

この範囲に外部の解析的仮定はない。Kähler 条件や完備性も使わない。
