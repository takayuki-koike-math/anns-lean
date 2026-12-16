# Chapter III　番号別早見表

番号から証明の範囲へ、宣言名から Lean の該当行へ移動できます。列の数字は印刷ページです。
演習には Appendix の解答開始ページを載せています。定義・記号には「定義」を付けました。
各行に一つの宣言を示しています。関連する主要な宣言は `python3 scripts/lookup.py III.1.41 --lean` のように検索できます。

[使い方と適用範囲](CHAPTER_III.ja.md) ・ [全章の索引](THEOREM_INDEX.md)

[English](CHAPTER_III_LOOKUP.en.md)

III.1.24 と III.1.26–45 を収録しています。III.1.37 は式 (135) など数学的内容に限ります。
III.1.25 と §1 前半は今回の対象外です。

## §1

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [III.1.24](THEOREM_INDEX.md#iii-1-24) | 選んだ変数での球面ノルムと一変数の Taylor 剰余 | 361 | — | [`ANNS.ChapterIII.Hardy.remark_1_24`](../ANNS/ChapterIII/HardyDiscNorm.lean#L22) |
| [III.1.26](THEOREM_INDEX.md#iii-1-26) | 定義　最後の変数についての位数と Weierstrass 多項式 | 377 | — | [`ANNS.ChapterIII.Weierstrass.Regular`](../ANNS/ChapterIII/RegularOrder.lean#L79) |
| [III.1.27](THEOREM_INDEX.md#iii-1-27) | 球面境界値と正則関数による完備化の表示 | 377 | — | [`ANNS.ChapterIII.Hardy.remark_1_27`](../ANNS/ChapterIII/HardyIdentification.lean#L100) |
| [III.1.28](THEOREM_INDEX.md#iii-1-28) | Weierstrass の除法 | 379 | — | [`ANNS.ChapterIII.Weierstrass.theorem_1_28`](../ANNS/ChapterIII/WeierstrassDivision.lean#L80) |
| [III.1.29](THEOREM_INDEX.md#iii-1-29) | Weierstrass の準備定理 | 380 | — | [`ANNS.ChapterIII.Weierstrass.theorem_1_29`](../ANNS/ChapterIII/Preparation.lean#L72) |
| [III.1.30](THEOREM_INDEX.md#iii-1-30) | 正則な方向への線形座標変換と局所環 | 381 | — | [`ANNS.ChapterIII.Weierstrass.lemma_1_30`](../ANNS/ChapterIII/RegularCoordinates.lean#L38) |
| [III.1.31](THEOREM_INDEX.md#iii-1-31) | 多項式と正則関数芽の商の同型、有限自由基底 | 382 | — | [`ANNS.ChapterIII.Weierstrass.proposition_1_31_algebra`](../ANNS/ChapterIII/WeierstrassQuotient.lean#L84) |
| [III.1.32](THEOREM_INDEX.md#iii-1-32) | 構造層の茎の Noether 性 | 382 | — | [`ANNS.ChapterIII.theorem_1_32`](../ANNS/ChapterIII/StalkAlgebra.lean#L45) |
| [III.1.33](THEOREM_INDEX.md#iii-1-33) | 構造層の茎の一意分解性 | 383 | — | [`ANNS.ChapterIII.theorem_1_33`](../ANNS/ChapterIII/StalkAlgebra.lean#L50) |
| [III.1.34](THEOREM_INDEX.md#iii-1-34) | 商の Noether 性と二重点の例 | 384 | — | [`ANNS.ChapterIII.remark_1_34`](../ANNS/ChapterIII/StalkAlgebra.lean#L66) |
| [III.1.35](THEOREM_INDEX.md#iii-1-35) | 定義　環の層と関係層 | 384 | — | [`ANNS.ChapterIII.Coherence.Relations`](../ANNS/ChapterIII/Relations.lean#L61) |
| [III.1.36](THEOREM_INDEX.md#iii-1-36) | 定義　局所有限生成と連接性 | 384 | — | [`ANNS.ChapterIII.definition_1_36`](../ANNS/ChapterIII/CoherentDefinition.lean#L85) |
| [III.1.37](THEOREM_INDEX.md#iii-1-37) | 数学的内容　近傍で共通の生成元と式 (135) | 384 | — | [`ANNS.ChapterIII.remark_1_37`](../ANNS/ChapterIII/GenerationEpi.lean#L93) |
| [III.1.38](THEOREM_INDEX.md#iii-1-38) | 連接でない二つの消滅イデアル層 | 386 | — | [`ANNS.ChapterIII.example_1_38`](../ANNS/ChapterIII/NoncoherentIdeals.lean#L67) |
| [III.1.39](THEOREM_INDEX.md#iii-1-39) | 連接層の三項補題 | 387 | — | [`ANNS.ChapterIII.proposition_1_39`](../ANNS/ChapterIII/ThreeLemma.lean#L69) |
| [III.1.40](THEOREM_INDEX.md#iii-1-40) | 正方とは限らない行列の核 | 387 | — | [`ANNS.ChapterIII.lemma_1_40`](../ANNS/ChapterIII/MatrixKernel.lean#L96) |
| [III.1.41](THEOREM_INDEX.md#iii-1-41) | 岡の第一連接定理 | 388 | — | [`ANNS.ChapterIII.theorem_1_41`](../ANNS/ChapterIII/OkaFirst.lean#L27) |
| [III.1.42](THEOREM_INDEX.md#iii-1-42) | 積近傍全体での有界次数の多項式関係 | 388 | — | [`ANNS.ChapterIII.lemma_1_42`](../ANNS/ChapterIII/PolynomialRelations.lean#L108) |
| [III.1.43](THEOREM_INDEX.md#iii-1-43) | 局所有限生成部分層とイデアル層 | 392 | — | [`ANNS.ChapterIII.proposition_1_43`](../ANNS/ChapterIII/AnalyticIdeals.lean#L37) |
| [III.1.44](THEOREM_INDEX.md#iii-1-44) | 強 Noether 性 | 392 | — | [`ANNS.ChapterIII.theorem_1_44`](../ANNS/ChapterIII/StrongNoetherian.lean#L67) |
| [III.1.45](THEOREM_INDEX.md#iii-1-45) | 任意の大域切断族の生成イデアル | 395 | — | [`ANNS.ChapterIII.corollary_1_45`](../ANNS/ChapterIII/GeneratedIdeal.lean#L102) |
