# III.2.17　束値形式の Dolbeault 作用素

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

[利用例](../Examples/ValuedForms.lean)　[公理と証明の依存先の検査](../Verification/ValuedFormsAudit.lean)　[宣言の索引](CHAPTER_III_LOOKUP.md)

ANNS v1.2 p.409 の式 (145)、Mini-Exercise III.2.17 と直後の段落を扱う。記号は `open ANNS.ChapterIII.ComplexGeometry` の下で、`E : HolBundle.Object A r`、`U : Opens X` とする。

## 切断上で使う

| 本文 | Lean |
| --- | --- |
| Aᵖ˒ᑫ(E)(U) | `E.data.Form U p q` |
| 複素線形な ∂̄ | `E.data.dbar U p q` |
| 各枠での式、増加多重指数による展開 | `E.data.formula_145`、`HolBundle.Presentation.Form.dbar_coord` |
| 層の射と二乗零 | `E.data.dolbeault p q`、`E.data.dolbeault_square p q` |
| O(E)(U) と (0,0) の核 | `E.data.sectionKernel U` |
| Ωᵖ(E)(U) と (p,0) の核 | `Tangent.omegaSections h p E U` |
| 正則切断を関数として扱う複素線形同型 | `Tangent.omegaKernel h p E U` |
| 複素ベクトル空間の層の核 | `Tangent.omegaKernelIso h p E` |

任意の許容座標と任意の正則局所枠の共通部分をさらに縮めて使える。切断は全ての局所表示に対する滑らかな係数列で、二重の変換則と次数の条件を課す。重なり上の比較は共通部分へ制限して行う。空被覆も含む貼り合わせを `Form.glue` で証明し、II.3.50 を使って層を得る。式 (145) の一意性と二乗零は `E.data.mini_exercise_2_17_i U p q`。計量を仮定しない。

## Appendix p.899 の計算

座標の変換には III.1 の式 (125) を適用し、枠の変換には正則な行列要素に対する積の微分を使う。通常の d では `Bidegree.WithFrame.exterior_transform` に dg ∧ η が残る。複素直線上で e′ = exp(z)e とおくと、e の係数の微分は e で 0、e′ で計算して元の枠に戻すと −dz となる。`Bidegree.WithFrame.Exponential.mini_exercise_2_17_ii` が両者の不一致を示す。逆行列、dz の非零性も検査する。局所定数の遷移に対する例外は `flat_transform`。

## 核の同一視

`Form.zero_iff` は (p,0) の場合に ∂̄ が消えることを各係数が正則であることへ帰着する。符号を含む係数の取り出しと III.1.18 の `Hartogs.separate_iff_analytic` を実際に経由する。表現のない核の元からも正則な切断を一意に復元する。

- p = 0 には `E.data.holomorphicKernel` があり、成分ごとに次元が違ってよい。
- 一般の p は `h : A.Pure n` の各純次元部分で使う。余接束の座標変換をヤコビ行列の転置で表し、外冪の座標を混合外積代数に入れる。テンソル積の各成分の取り出し・復元から `Tangent.omegaEncoding` を構成する。r = 0、n = 0、p > n を除外しない。
- `Tangent.omegaKernel_eval` が任意の枠での値を、`omegaSections_restrict` が制限を、`omegaKernelIso_ι` が核の射を特定する。Ωᵖ(E) は III.2.14 の `Tangent.omegaWith`。この加法群としての切断と関数表示の対応は `underlyingGroups` で照合する。∂̄ の圏論的な核は mathlib の `kernel` とし、`Encoding.isKernel` で普遍性を示した。
