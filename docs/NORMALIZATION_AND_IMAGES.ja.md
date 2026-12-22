# III.2.167–172　正規化、Stein 分解と固有像

入口は `import ANNS.ChapterIII.NormalizationAndImages` です。[利用例](../Examples/NormalizationAndImages.lean) と [依存・公理検査](../Verification/NormalizationAndImagesAudit.lean) を用意しています。

以下の名前は主に `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` の下にあります。局所環付き空間上の茎、射、構造層には第II章の定義を用います。

| ANNS | 主な宣言 | 内容 |
| --- | --- | --- |
| 167 | `Normalization.third_coherence` | 被約複素空間の弱正則関数の層の連接性と正規化の存在 |
| 168 | `CuspNormalization.exercise` | 尖点での茎の像、正規化と連続弱正則関数の例 |
| 169 | [固有直像の接続](../ANNS/ChapterIII/ProperDirectImage.lean) | 既存の Grauert の固有直像定理 |
| 170 | `SteinFactorization.factorization` | 連結ファイバーをもつ固有全射と有限射への分解 |
| 171 | `SingularLocus.coherent_support` | 連接層の台の解析性 |
| 171 直後 | `analytic_proper_range`、`analytic_proper_image` | 固有射の像、解析的部分集合への制限が固有な場合の像 |
| 172 | `ANNS.ChapterIII.ComplexGeometry.Chow.chow` | 射影空間の解析的部分集合を有限個の斉次多項式で表示 |

### 弱正則関数と尖点

III.2.167 の `Normalization.section_iff` では正則点上の正則関数の局所有界性を、元の開集合での一意な切断で判定します。正規化写像の定義 `IsNormalization` には正規点上での同型、構造層の直像の環同型、構造射との可換性を含めています。

Appendix の III.2.168 と同じく、t ↦ (t²,t³) による引き戻しの像を原点での一次係数の消滅で判定します。`stalk_range` の条件は `HasDerivAt f 0 0` です。引き戻しが t となる関数は原点で正則にならず、連続性と弱正則性を `weak_example` で確認できます。

III.2.171 には既存の茎の台の判定を再利用しています。Appendix の局所行列の階数条件が結論とする解析性をここで呼び出し、構造層の直像に適用します。III.2.172 の `coordinates` は任意の非零斉次座標での同値を述べます。使う多項式は mathlib の `MvPolynomial (Fin (n+1)) ℂ` です。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
