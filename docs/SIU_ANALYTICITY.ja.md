# III.2.103　Siu の解析性定理と分解

**旧版からの移行**　[旧入力 `DesingularizationInput` には反例があります](RESOLUTION.ja.md)。この仮定を取る含意の前提は満たせません。旧入力なしで利用するには `theorem_2_103_direct` を使えます。

`import ANNS.ChapterIII.SiuAnalyticity`。[用例](../Examples/SiuAnalyticity.lean) と [公理・依存検査](../Verification/SiuAnalyticityAudit.lean)。

## 任意の正の実しきい値を使う場合

多重劣調和関数 u について、`ANNS.ChapterIII.SiuLevels.euclidean_dense` は有限値点が稠密な n 次元領域（n ≥ 1）で、任意の c > 0 に対して ν(u,x) ≥ c を満たす点の集合が解析的であることを与えます。`atlas_analytic` は純正次元の多様体上の局所ポテンシャルを持つカレントに適用します。カレントの規格化ではポテンシャルのしきい値を c/(2π) とします。

1. k ≥ 1 個の補助変数 w を加え、中心 z、半径 ‖w‖ の閉球上の u の最大値 V を考えます。`peak_psh` はこの球が領域に含まれる開集合で V の多重劣調和性を証明します。
2. `rate_iff` で、ν(u,x) ≥ c と、すべての k ≥ 1 で重み ((n+k)/c) V に対して (x,0) で 1 が乗数イデアルに属さないことが同値になります。発散の判定では等号の場合も含めます。
3. III.2.134 の連接性と零切片への引き戻しで各 k の条件は解析的です。`Oka.Grauert.AnalyticSets.arbitrary` によってその共通部分も解析的です。近傍の大きさを k によらず固定する必要はありません。

## 正閉 (1,1) カレントと式 (175)

* `theorem_2_103_loci ht` はポテンシャル同値類の一意存在を含みます。上位集合は閉解析的で余次元は 1 以上です。`prime_data` は正の一般係数を持つ素因子の可算性、しきい値を固定したときの局所有限性、係数が下限であり一般点で達成されることをまとめます。ここまでは次元によらず特異点解消を使いません。
* `surface hn ht` は複素次元が 2 以下で `Siu.Result` を返します。`surface_decomposition` は (175) の一意存在、`surface_series` は同じ幾何学的積分カレント族による弱収束と各試験形式での絶対収束を取り出します。III.2.167 の正規化と今回の解析性を使うので、外部入力はありません。
* 高次元では `theorem_2_103_sources` が各素因子の積分に使う `Integration.Source` の存在だけを受けます。`theorem_2_103_terms` は既に積分カレントがある場合です。`theorem_2_103_general` は 反例のある旧入力を使う含意です。解析性はすべての入口で内部から得ます。 正の全次元で [正則部分からの直接構成](DIRECT_CURRENT_COMPARISON.ja.md) の `theorem_2_103_direct` がこれらの追加入力なしで使えます。

[分解と収束](SIU_DECOMPOSITION.ja.md)・[局所ポテンシャル](SIU_POTENTIAL_COMPARISON.ja.md)・[分冊の記録](OKA_CONNECTIONS.ja.md)。ANNS v1.2 p.457、pp.470–471、[De3, Thm. (2.10), Lem. (2.17), Thm. (2.18)]。第166–170分冊を採用しました。
