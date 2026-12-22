# III.2.198–203　懸垂のコホモロジーと小分母

入口は `import ANNS.ChapterIII.KazamaComparison` です。[利用例](../Examples/KazamaComparison.lean) と [依存・公理検査](../Verification/KazamaComparisonAudit.lean) を用意しています。

主な名前空間は `ANNS.ChapterIII.Kazama` です。[回転差分の計算](KAZAMA_CALCULATIONS.ja.md) で導入した作用素を、商多様体の開集合上での II.3.61 のコホモロジーとつなぎます。

* III.2.198 の `Suspension.BaseCurve.kazama_of_norm` は 1 < ‖a‖ と θ の無理性から `Statement` を証明します。次数 2 以上の消滅、(233) 成立時の基底からの引き戻しによる位相線形同型と一次元性、不成立時の非 Hausdorff 性と無限次元性を含みます。`pullDerived_iso` で使う写像は射影の構造層の射に由来します。
* III.2.199 の `Suspension.sheafZero` と `sheafOne` が (234) の両同型です。`zero_induced`、`one_coinduced` は構造層の切断のコンパクト開位相と二つの開集合の共通部分からの商位相を特定します。`sheafZero_natural` と `sheafOne_natural` が制限に対する可換性、`higher` が高次消滅を与えます。
* III.2.200 は `germ_isomorphisms` と `germCoefficient` です。零切断を含む全開近傍またはその穴あき部分での H¹ の直極限を取ります。半径を縮める族の共終性を使い、自然な制限と定数 Laurent 係数を照合します。III.2.201 の注意のとおり、固定半径での一次元性を必要としません。
* III.2.202 の算術条件は `bound_phase_iff` です。第I章の Diophantine 条件との関係は `bound_of_diophantine`、`Factorial.strict_implication`、不成立角の残留性は `residual_zero` が与えます。この族での Mθ のテータ群・野生群の判定と実際の直線束への適用は [III.2.202](TOROIDAL_GROUPS.ja.md) にあります。
* III.2.203 では `Suspension.reduce_to_seam`、`Euler.unsolvable`、`Suspension.seam_outside` でコサイクルの両方向を扱います。大域の滑らかな形式と第一 Chern 類への接続は [PuncturedFlatness](PUNCTURED_FLATNESS.ja.md) にあります。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
