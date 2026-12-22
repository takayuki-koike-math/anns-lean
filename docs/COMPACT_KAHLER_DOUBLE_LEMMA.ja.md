# III.2.125　コンパクト Kähler 多様体での ∂∂̄ 補題

ANNS v1.2 pp.475–476。入口は `import ANNS.ChapterIII.CompactKahlerDoubleLemma`。
[利用例](../Examples/CompactKahlerDoubleLemma.lean) と [依存・公理の検査](../Verification/CompactKahlerDoubleLemmaAudit.lean)。

## 平坦係数

`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge` の `lemma_2_125 g u hg hv hc` を使う。`u` は選んだ正則枠のユニタリ平坦性、`hg` は Kähler 条件、`hv` は型、`hc` は接続で閉じていることを表す。結論は順に D、∂、∂̄ による完全性と `DoubleExact` の同値。各作用素の像には混合形式を許し、二重原始形式は指定した型で得られる。

* `typed_potential` は (p+1,q+1) 型の D 完全形式に (p,q) 型の原始形式を返す。
* `edge_exact_zero` は p=0 または q=0 のときの消滅を与える。
* `mixed_split` では III.2.120 を再利用し、`hol_split` では星作用素によってもう一方の分解を導いた。`double_of_perp` が混合交換関係と随伴像の直交性で残る項を消す。

## 実ポテンシャル

`Presentation.Dolbeault.ScalarForms.Smooth` の `lemma_2_125_real` は実 (0,0) 形式を返す。`real_function_potential` はさらに大域関数 `f : X → ℝ` を与え、その滑らかさと全座標での等式 ω = i∂∂̄f を示す。III.2.118 で用いた虚部の計算を使う。この結果に構造層の正次数コホモロジー消滅の仮定は要らない。
