# III.2.157、165　Stein 空間の定義と岡–Cartan の基本定理

ANNS v1.2 pp.498, 508。入口は `import ANNS.ChapterIII.OkaCartanSpaces`。
[利用例](../Examples/OkaCartanSpaces.lean) と [依存検査](../Verification/OkaCartanSpacesAudit.lean)。
以下は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` の宣言。

| 番号 | 利用する定理 | 内容 |
|---|---|---|
| 定義 III.2.157 | `definition_2_157` | 正則凸性を元の構造層の大域切断の絶対値の上限で表し、点分離と合わせた定義を得る。空のコンパクト集合にも成立 |
| 定義 III.2.157 | `stein_iff_oka` | 複素空間が Stein であることと、その被約化での Oka の条件は同値 |
| 定理 III.2.165 | `theorem_2_165` | `IsComplexSpace R`、`SteinSpace R`、`Coherence.Coherent M` から A・B が従う |
| A | `theorem_2_165_A` | 各点で茎を生成する有限個の大域切断が存在する。`cartan_compact` ではコンパクト集合の近傍で共通に選べる |
| B | `theorem_2_165_B` | II.3.61 の `sheafCohomology` が全正次数で零対象になる |

被約性の仮定はない。A・B の結論は元の構造層の加群層に関するもの。被約化からの持ち上げ `lift_reduced_global` は `stein_iff_oka` の逆向きに用いる。原文で定義直後に引用される強 1 完備性との同値はここに含まれない。`SteinManifold` は `SteinSpace` と `NonSingular` の連言で、複素空間であることは他の述語と同じく別途指定する。

## ファイル対応

[領域版](OKA_CARTAN_DOMAINS.ja.md) と `CartanSections`、`CartanCohomology` を共用する。多変数関数論側で検証済みの cartan-space から以下の 4 本を採用し、ANNS 側で `SteinSpaceNumbers` を加えた。Oka 0.64.0 への追加ソースは不要。入力版の SHA256SUMS の SHA-256 は `da08657e177eca44781964d739c30a12a8f18a68856829c1c8baaf00c1705823`。

```text
27939a4ed43c157ee09e85fff14491d901a3aade03d750183bea709b92655bf4  ANNS/ChapterIII/SteinHull.lean
f3b0c6dc887187c2649b93612b2df0bd10a2677db4f0fd7b274a00c16ab86d66  ANNS/ChapterIII/SteinSpaceCriterion.lean
35af7457ce0bc1d9e0bbb46a042f6dcbec90f6913ff042b539313ba781719894  ANNS/ChapterIII/SteinSupremum.lean
cb258962f4c21c702957b8568f9872bdb509cd0b900f2f385cda1921f06366b3  ANNS/ChapterIII/CartanSpace.lean
```
