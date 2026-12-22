# III.2.196　因子補集合の排出関数、Lefschetz 写像、両側の消滅

`import ANNS.ChapterIII.OhsawaLefschetz`。名前空間 `ANNS.ChapterIII.Ohsawa`。検査した用例は [Examples/OhsawaLefschetz.lean](../Examples/OhsawaLefschetz.lean)。

* `remark_2_196 hD h g kg d a` は III.2.194 の原文と同じ、コンパクト連結 Hausdorff 第二可算、純次元 2 の Kähler 多様体、非零有効 Weil 因子 D と [D] の滑らかな Hermite 計量 h の仮定です。曲率は台の各点で全接空間上正定値。M は `outside A D`。追加の解析的な入力はありません。
* `divisor_exhaustion` は 1 以上の滑らかな多重劣調和排出関数で、コンパクト集合の外で狭義、台を含む開集合と M の共通部分で元の −log |σ_D|²_h に一致するものを構成します。第139分冊で未指定だった加法定数を定めました。
* `outside_compact_holomorphic`、`outside_top_zero` はそれぞれ H_c^{1,0}(M)=0、H^{2,1}(M)=0 を含み、任意の純次元にも使えます。後者は第143分冊の多重劣調和な重みの選択と有限性を使います。
* `lefschetz_2_196` は H_c^{1,0}(M) ≃ₗ[ℂ] H^{2,1}(M)。`lefschetz_2_196_apply`、`compactLefschetz_class`、`omegaCycle_asMixed` により順に、制限 Kähler 計量の形式 ω を掛ける写像、代表元の類、実際の ω ∧ v に帰着します。III.2.126 の `Hodge.DeRham.wedge_anti` を再利用。
* 原文で引用する一般の Lefschetz 同型定理の証明は含みません。この場合に左右の消滅を別々に示し、構成した外積写像の全単射性を導いています。増大度の制御には III.2.195 の `lemma_2_195` を、有限位数の極を許す近似については第119分冊の `theorem_2_194` を参照してください。

## 出典と検証

ANNS v1.2, p. 540, Remark III.2.196 が参照する [De2, Theorem 3 and (8), pp. 284 and 294] のうち、本文の指定した場合を直接証明しています。一般定理を仮定する箇所はありません。[受領した第139–144分冊](OKA_CONNECTIONS.ja.md) の証明をそのまま用いています。

[依存検査](../Verification/OhsawaLefschetzAudit.lean) は外積、台付きコホモロジー、消滅、有限次元性、重みの選択および正規化した排出関数への依存を確認します。`python3 scripts/lookup.py 2.196 --axioms` から各宣言を検索できます。
