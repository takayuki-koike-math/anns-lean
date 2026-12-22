# III.2.102–103、118　Siu 分解の局所ポテンシャルの構成

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。旧入力なしで利用するには `theorem_2_103_direct` を使えます。

ANNS v1.2 p.457、pp.470–471。入口は `import ANNS.ChapterIII.SiuPotentialComparison`。
[用例](../Examples/SiuPotentialComparison.lean) と [依存検査](../Verification/SiuPotentialComparisonAudit.lean)。

## 使い方

名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu`。
[III.2.103 の分解の証明](SIU_DECOMPOSITION.ja.md) における `LocalPotentials` を
III.2.118 から導いた。

下表の解析性は [SiuLevels.analytic_input](SIU_ANALYTICITY.ja.md) で証明済みです。任意の正の複素次元で [`theorem_2_103_direct`](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) が使えます。下表では個々の中間定理の仮定を示します。

| 宣言 | 結論 | 中間定理の入力 |
|---|---|---|
| `unique_potential` | 閉半正値 (1,1) カレントの多重劣調和ポテンシャルの同値類の存在と一意性 | なし |
| `maximal_coefficient` | 素因子を引いて正値性を保つ係数と Lelong 数の下限の比較の両向き | 該当する積分カレントを指定 |
| `theorem_2_103_curve` | 曲線上の Siu 分解、上位集合、残余、係数と一意性 | なし |
| `with_given_terms`、`smooth_primes` | 積分カレントの族を与えた場合、または全ての素因子が滑らかな場合 | 正の有理数での上位集合の解析性 |
| `theorem_2_103_of_analyticity` | 正の純次元での一般の分解と一意性 | 上記の解析性と、反例のある旧入力 |

上位集合の解析性と各素因子のカレントを内部で導く経路は [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) の `theorem_2_103_direct`、`formula_175_direct` です。

`Result.decomposition` は分解の存在と一意性、`Result.for_potential` は指定した代表の
同値類での結論を取り出す。正の次元はテストの双次数から従う。

## 座標との照合

1. `Localized.extend` で複素座標上のテストを Chapter I の実交代形式へ移し零延長する。
   III.2.100 の `Frame.form_d`、`ChartTest.testD_extend` とテストの台の評価を使い、
   `read_stokes` で閉性を照合した。テスト次数が零の場合は双次数で処理した。
2. `Bidegree.Frame.Localization.automatic` は投影に沿う全方向の正測度から各成分の
   分布としての連続性を導く。連続性の成り立つ定数形式の部分空間が真なら、
   それを消す非零の線形汎関数を一点の Dirac 測度に掛ける。双次数と射影の分離性に反する。
   `components` が III.2.118 の仮定となる実閉半正値の係数カレントを返す。
3. `Localized.displays` は実体積と複素体積の倍率 2ⁿ と水平テストの規格化 2⁻⁽ⁿ⁻¹⁾ から
   III.2.99 で用いた作用の係数 2 を導く。
4. `Piece.compat` で二つの座標上の作用が制限と変換に関して整合することから、
   重なり上の差が多重調和であることを示す。`Localized.local_potentials` がこれらを貼る。

一般次元の `AnalyticInput` は [De3, Theorem (2.10)] の該当部分。
`Resolution.DesingularizationInput` は積分カレントの存在にのみ使用した。
