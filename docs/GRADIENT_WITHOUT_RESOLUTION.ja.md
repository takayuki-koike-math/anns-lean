# III.2.57 と式 (164)　Łojasiewicz の勾配不等式

ANNS v1.2 p.432、[Lo2]。入口は `import ANNS.ChapterIII.GradientWithoutResolution`、名前空間は `ANNS.ChapterIII.GradientGraph` です。[用例](../Examples/GradientWithoutResolution.lean) と [依存検査](../Verification/GradientWithoutResolutionAudit.lean) があります。

* `theorem_2_57 ho hf ha` は有限次元実 Euclidean 空間で、開集合 Ω、その上の実解析関数 f、点 a ∈ Ω を受け取ります。開近傍 a ∈ U ⊆ Ω、定数 c > 0、指数 0 < θ < 1 を取り、すべての x ∈ U について c |f(x) − f(a)|^θ ≤ ‖Df(x)‖ を返します。微分には作用素ノルムを使います。
* `formula_164 ha hf` は任意の有限次元実ノルム空間で、Ω が a の近傍であることと a での実解析性から同じ結論を返します。臨界点を含みます。
* `holomorphic_squares` は正則関数の絶対値の二乗和への応用です。共通零点での解析性、零点集合の同定、近傍での不等式が一緒に得られます。

## 主化に依存しない証明

Oka 第171・172分冊（gradient-curves、gradient-inequality）を採用しました。複素解析関数 F の値と微分について、F ≠ 0 かつ t dF = F L となる点の集合の閉包を調べます。F = 0 の上で t ≠ 0 とすると、解析曲線に持ち上げた微分不等式から F の恒等的な消滅が従い、閉包の取り方に矛盾します。これを `scalar_order` で冪評価にし、正規化した方向のコンパクト性で指数を一様化します。実解析関数の複素化と座標変換は従来の `Gradient` の補題を再利用します。

III.2.71、III.2.72 の存在入力を使わずに成立します。[主化を使う別導出](GRADIENT_RESOLUTION.ja.md) も従来の名前で利用できます。主化・解消の一般存在そのものは別の問題です。