# Levi 平坦な境界を持つ Stein 領域

ANNS v1.2、III.2.191、pp.530–531、[Nem]。 `import ANNS.ChapterIII.NemirovskiBoundaryTheorem`。[用例](../Examples/NemirovskiBoundaryTheorem.lean) と [依存監査](../Verification/NemirovskiBoundaryTheoremAudit.lean)。

`ANNS.ChapterIII.Nemirovski.on_neighborhood` は境界近傍でのみ与えられた関数について本文の非存在を述べます。`theorem_2_191` では外側で任意の値を取る関数として扱えます。純複素次元 2、Stein 性、境界が非空コンパクトで Levi 平坦という仮定を置きます。定義関数の微分が零にならない条件は `RegularPoint` です。領域全体の相対コンパクト性は不要です。

本文でレベル面の積分を用いる箇所を、閉じたレベル帯での滑らかな切り取りで処理します。`tangential_divide` は III.1.12 の除法、`stokes_profile` は III.2.105 の Stokes を使います。`cutoff_limit` で極限を取り、非負性から内側での消滅を得ます。Stein 領域上の狭義多重劣調和関数との接触点で得られる正値性と矛盾します。

[Oka 接続記録](OKA_CONNECTIONS.ja.md) 第106〜109分冊。数式と証明は受領したモジュールを使用し、章の番号・索引・用例・依存監査と統合しました。
