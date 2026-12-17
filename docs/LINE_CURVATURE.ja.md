# III.2.21　直線束の局所重みと曲率類

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 p.413、Appendix p.900 の Mini-Exercise III.2.21 の解答を扱う。[利用例](../Examples/LineCurvatureForms.lean) は `import ANNS.ChapterIII.LineCurvatureForms` だけで動く。

## 式 (149)

`L : HolBundle.Object A 1`、`h : L.data.Metric` とする。局所枠を含む表示を `a` と書く。

- `h.lengthSq a` は aⱼ、`h.weight a` は φⱼ = −log aⱼ を実数値関数として与える。正値性と滑らかさは枠の定義域上で主張する。`h.φ a` は同じ関数を座標で表した複素係数、`h.localWeight a` は対応する 0 形式。
- 規約 eₖ = gⱼₖ eⱼ で、`lengthSq_change` が aₖ = |gⱼₖ|²aⱼ、`weight_change` が φₖ = φⱼ − log |gⱼₖ|² を与える。
- `formula_149_gamma` は指数関数の連鎖律と式 (147) を使い、Γₕ = −∂φⱼ を示す。`lineTheta_partial` と `formula_149` は式 (148) と III.1.11 の規格化から Θₕ = ∂∂̄φⱼ、(i/2π)Θₕ = ddᶜφⱼ を与える。
- `lineTheta_change` は階数 1 の共役変換を簡約する。`curvatureForm` は大域的なスカラー形式、`lineTheta_type`、`lineTheta_closed`、`lineTheta_real` は iΘₕ の型、閉性、実性を確認する。`logTransition_harmonic` は枠を替えたときに生じる log |gⱼₖ|² の ∂∂̄ が消えることを示す。

## Mini-Exercise と式 (150)

`h.ratio h' x` は |e|²ₕ′ / |e|²ₕ である。`ratio_apply` は x の上の任意の局所枠で同じ値になることを示す。`h.ψ h'` がその負の対数で、`mini_2_21_rescale` が滑らかさ、指数による再スケール、一意性をまとめる。

`formula_150` は各表示で (i/2π)(Θₕ′ − Θₕ) = ddᶜψ を証明する。`realPrimitive` は大域的な実 1 形式 dᶜψ であり、`exact_difference` がその外微分を計算する。

`P.RealForms U k` は全表示での実 k 形式で、重なりの条件には底空間の座標変換のみを用いる。`P.realD` と `P.realD_square` から閉形式と完全形式を取り、商を `P.DR U k` とした。`h.mini_2_21 h' U` はこの実ベクトル空間で `h'.realClass U = h.realClass U` を与える。全体では `U := ⊤` とする。整数係数の第一 Chern 類との比較は別の命題 III.2.22 に属する。

[公理と依存経路の検査](../Verification/LineCurvatureFormsAudit.lean) · [一般階数](CHERN_CONNECTIONS.ja.md)
