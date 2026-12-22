# III.2.203　穿孔した懸垂空間での大域ポテンシャルと平坦性

`ANNS.ChapterIII.PuncturedFlatness` を import し、`ANNS.ChapterIII.Kazama.Suspension.Punctured` を開きます。[利用例](../Examples/PuncturedFlatness.lean) と [第198–202項の議論](KAZAMA_COMPARISON.ja.md) も参照できます。

* `both_of_norm` は ‖a‖ > 1 と θ の無理性から、作用 (z,w) ↦ (az, exp(2πiθ)w) による w ≠ 0 の商に関する原文の二つの主張を与えます。楕円曲線の被覆は `BaseCurve.windows` で作ります。
* `double_iff` は全ての d 完全な滑らかな (1,1) 形式に対する大域 ∂∂̄ 原始関数の存在と式 (233) の同値です。`potential_iff_pluri` は2開集合の貼り合わせにより多重調和関数の差に帰着し、`pluri_iff_bound` が回転差分と結び付けます。`no_potential` は指数下界が成立しないときの反例の存在です。
* `flat_iff_cast` は (233) のもとで任意の正則直線束に III.2.131 を適用し、III.2.123 のユニタリ平坦性を II.3.86 の整数第一 Chern 類の実係数への像の消滅と比較します。実係数の類を層コホモロジーで直接比較します。

原文は ANNS v1.2 pp.548–549、[KaT1, Theorem 3.3]。Oka 担当の第68–71・78分冊からの [ファイル別対応](oka-connections.json) を収録しています。
