# III.2.96–97　解析的部分集合上の積分

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。旧入力なしで利用するには `theorem_2_96_direct` を使えます。

III.2.96 の積分カレントは[正則部分からの直接構成](REGULAR_STOKES_THEOREM.ja.md)で任意次元の閉性まで得られます。`Integration.IsIntegral` との同値は [`isIntegral_iff_regular`](../ANNS/ChapterIII/AnalyticIntegral.lean#L77) です。以下では滑らかな固有改変を使う別の証明と、III.2.97 を説明します。

`import ANNS.ChapterIII.AnalyticIntegrationCurrents` で利用できる。主な名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration`。
原文は ANNS v1.2 pp.453–454。利用例は `Examples/AnalyticIntegrationCurrents.lean`。

## 入り口と仮定

- `standard_current` は周囲の複素多様体の純次元、閉解析的部分集合、その被約構造の各点での次元、p ≤ n と、III.2.72 の `Resolution.DesingularizationInput` を取る。第 I 章のテスト空間に必要な座標被覆とコンパクト消耗列は構成する。
- `theorem_2_96` は同じ主張を任意の被覆と消耗列で与える。結論は `∃! T, IsIntegral … T`。最初の引数群には周囲のアトラスの純次元証明を渡す。`Source.exhaustions` は消耗列の交換を扱う。
- `of_source` には固有改変のデータだけを渡せる。滑らかな場合の `theorem_2_96_smooth`、零次元の `theorem_2_96_zero` は特異点解消の存在を仮定しない。空集合でも点ごとの次元条件を使える。
- `source_of_resolution` は旧入力を取るため、実際の構成には使えません。一般の存在には [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) の `theorem_2_96_direct` が使え、有限射影による質量評価と正則部分の Stokes だけで十分です。

## 公式 (172)

`Source.regularHomeo` は例外集合を除いた部分と実際の正則部分との同相写像。`Source.regular_iso` はそこでの解析的同型を与える。
例外集合は滑らかな解消空間のどの成分も含まない。III.2.93 により各実座標の体積について零測度である。
`Source.Computes` は正則部分のチャートでの有限和と各項の絶対可積分性を含む。空ならゼロとする。
`Source.current_unique` は二つの解消上の分割を正則部分に制限し、混合積の可積分性、チャート変換の正の行列式、係数変換則を使い比較する。共通の解消は不要。

## 作用、双次数、正値性

第 I 章の実交代形式に複素数値を許し、テスト空間の連続双対にカレントを置いた。
`Source.current_closed` は固有写像に対する I.8.22 の Stokes を使う。次数 0 のテストに作用する場合はその下の次数がない。
`Bidegree.Frame.realize` は III.1 の複素外積代数を任意次数で実交代写像に移す。
実基底を x₁,y₁,… の順で組み、`evaluate_volume` は III.1 の複素体積の値が 2^p になることを示す。
`test_value` で基本積の値は 2^p 倍の行列式の絶対値の二乗。`Source.current_type` は別の双次数でゼロ、
`Source.current_positive` は強半正値なテストで非負、`Source.current_weak` は III.1.7 による弱半正値なテストでの非負性を与える。

`Source.measure_coefficients` は各固定テスト形式へのスカラー乗法の作用を、正則部分に集中する有限 Borel 測度の有限複素線形結合で表す。
`Source.order_zero` はこの表示から有界な滑らかな乗数について上限ノルムでの評価を導く。
`Source.support_subset` は A 上で点ごとにゼロなら消滅することを、`Source.current_compact` は A がコンパクトな場合の台の主張を与える。

## III.2.97

`Source.along` は形式の台と A との交わりがコンパクトなときに、逆像のコンパクト集合を用いて定義する。
`along_eq` と `absolute` は正則部分での積分と絶対収束を与える。`exists_cutoff` で台の交わりの近傍で 1 になる切断関数を作る。
`remark_2_97` はその任意の選択で積分がカレントの値に一致することを示す。`along_test` は元からコンパクト台のとき、`along_unique` は解消を変えたときの比較。
