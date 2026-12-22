# 大沢の補題と台の上での曲率下界

ANNS v1.2、III.2.195、p.538、式 (229)・(230)。 `import ANNS.ChapterIII.OhsawaEstimate`。[用例](../Examples/OhsawaEstimate.lean) と [依存監査](../Verification/OhsawaEstimateAudit.lean)。

`ANNS.ChapterIII.Ohsawa.lemma_2_195` は本文の純複素次元 2 を含む次元 n で、完備 Kähler 計量、滑らかな多重劣調和関数 ψ、コンパクト台を持つ ∂̄ 閉の (n,1) 形式 v を取ります。固定枠で自明直線束を表示し、計量を exp(−ψ) とします。v の台上の曲率下界 c > 0 から、最大分布的 ∂̄ のグラフ、カレントの方程式、‖a‖² ≤ c⁻¹ ‖v‖² を同時に得ます。

`formula_230` は随伴の定義域と次の微分の核の共通部分での評価です。`cost` は v が消える点で曲率が退化する場合も扱います。`line_solution` は半正の直線束に使えます。III.2.107–108 の完備計量での近似と重み付き評価に帰着します。

[Oka 接続記録](OKA_CONNECTIONS.ja.md) 第110分冊を使用しています。近似定理 III.2.194 は別項目です。
