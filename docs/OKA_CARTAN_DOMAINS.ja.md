# III.2.162　岡–Cartan の基本定理 A・B

ANNS v1.2 pp.504–505。入口は `import ANNS.ChapterIII.OkaCartanDomains`。
[利用例](../Examples/OkaCartanDomains.lean) と [依存検査](../Verification/OkaCartanDomainsAudit.lean)。

## 定理番号で使う

`ANNS.ChapterIII.Cartan.theorem_2_162` は III.1.41 の `holomorphicSheaf Ω` 上の加群層をとる。仮定は §2.10 の正則凸包条件 `DomainConvex Ω` と III.1.36 の `Coherence.Coherent M`。連結性や境界の正則性は不要。Levi 条件や多重劣調和消尽から正則凸包条件を導く段階は含まない。

| 番号 | 利用する定理 | 結論 |
|---|---|---|
| III.2.162 (A) | `theorem_2_162_A` | 各点の茎を生成する有限個の大域切断を与える。さらに `domain_compact` はコンパクト集合の近傍で共通の有限族を与える |
| III.2.162 (B) | `theorem_2_162_B` | II.3.61 の `sheafCohomology` の値が全正次数で零対象になる |

`domain_convex_iff` は正則凸包の条件を Oka の定義に移す。茎の生成は `Coherence.spans_iff_local`、消滅は II.3.66 の `ANNS.ChapterII.Underlying.compare` 経由で示した。Oka 0.64.0 への追加ソースは不要。

## 接続ファイル

多変数関数論側が検証した cartan-domain 版の `CartanSections`、`CartanCohomology`、`CartanDomain` を採用し、`CartanDomainNumber` で原文の番号と型を対応させた。入力版の SHA256SUMS の SHA-256 は `f82d9045cc9da12a205b8005f89cd3885511f8e8cb4ad1cd30edc1a5b574bf47`。

```text
4d2f4917867440bc757385997a5047570cf9b9a7abceed04933a774e2b1a44ca  ANNS/ChapterIII/CartanSections.lean
ba00b1d1c4e8a4de7dea523e4c5d4f79d04e8a81216b500cab6002d0c93e0c40  ANNS/ChapterIII/CartanCohomology.lean
2f5fd30a601afe1955ed4ebcf215f5cda8676a30afc9d107823d9c836f5920a1  ANNS/ChapterIII/CartanDomain.lean
```
