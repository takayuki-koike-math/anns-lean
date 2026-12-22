# ANNS II §1 · Siegel’s majorant theorem

[Theorem II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225) is on p. 207. [Example](../Examples/Siegel.lean) · [Chapter II](CHAPTER_II_LOOKUP.en.md) · [第II章](CHAPTER_II_LOOKUP.md)

```lean
import ANNS.ChapterII.Siegel

#check SiegelMajorant.theorem_II_1_1
#check SiegelMajorant.theorem_II_1_1_exists
```

Use the first declaration when you have a complex formal solution of (59) with constant term zero and linear term one. The second constructs a solution from the hypotheses on the parameters. Both give a positive radius ρ at which the sum of the absolute coefficients weighted by ρⁿ converges.

The sequence e is indexed by natural numbers. Only positive indices enter the assumptions. For α, R, M > 0 the hypotheses are positivity of e, the lower bound (2j)⁻ᵅ ≤ eⱼ, and e(p−q) ≤ e(p) + e(q) for 0 < q < p. The function `complexFormalMajorantLHS` encodes the weighted left side of (59). The division on the right takes place in the formal power series ring.

## 第II章 §1 の使い方

式 (59) を満たす複素形式解で定数項が 0、一次係数が 1 のものを既に持つ場合は一つ目を使います。二つ目は解の存在を含みます。結論は、ある正の ρ に対して係数の絶対値に ρⁿ を掛けた級数が収束することです。独立のパッケージを追加する必要はありません。

| ANNS | 宣言（名前空間は `SiegelMajorant`） | 内容 |
|---|---|---|
| II.1.1 | `theorem_II_1_1` · `theorem_II_1_1_exists` | 形式解の収束と解の存在 |
| II.1.2 | `complex_formal_equation_iff_recurrence` · `complexMajorantSolution_exists_unique` | (59) と (60) の同値、解の一意性。2～4次の計算例は独立の宣言にはしていません。 |
| II.1.3 | `remark_II_1_3_coeff` · `remark_II_1_3` | R = M = K の係数変換と、正の R, M に対する半径 ρ / max(R,M) での収束 |
| II.1.4 | `lemma_II_1_4` | 積の不等式 (62) |
| II.1.5 | `lemma_II_1_5` | (63) と (64) から係数比較 (68) |
| II.1.6 | `lemma_II_1_6` | 減少列の評価 (69) |
| II.1.7 | `lemma_II_1_7` | 再帰列の上界 (71) |

## Proof sources

The original SiegelMajorant proofs use the same pinned mathlib revision as ANNS. The integrated modules keep their Lean namespace. Imports now use `ANNS.ChapterII.Siegel`. Local adjustments update deprecated lemma names and simplify tactics. [Remarks.lean](../ANNS/ChapterII/Siegel/Remarks.lean) adds the rescaling result and a comparison theorem for the two formal solutions. The scale reduction uses a direct coefficient estimate. [Source hashes](SIEGEL_SOURCES.json) identify the imported files and this adaptation.
