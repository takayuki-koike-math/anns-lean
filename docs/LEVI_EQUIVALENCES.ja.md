# §2.10・III.2.162　Levi 問題と岡–Cartan の定理

入口は `import ANNS.ChapterIII.LeviEquivalences` です。[利用例](../Examples/LeviEquivalences.lean) と [依存・公理検査](../Verification/LeviEquivalencesAudit.lean) を用意しています。

名前空間は `ANNS.ChapterIII.Cartan` です。有限次元複素座標空間の開集合 Ω について、正則凸性を表す `DomainConvex Ω` が既存の III.2.162 への入口です。

| 与えられた仮定 | 正則凸性との同値 | 直接の応用 |
| --- | --- | --- |
| 正則領域 | `domain_iff_holomorphy` | `domain_of_holomorphy` |
| 滑らかな狭義または弱い多重劣調和排尽 | `domain_iff_strict`、`domain_iff_weak` | III.2.162 の従来の入口へ移す |
| 連続な多重劣調和排尽 | `domain_iff_continuous` | `domain_of_continuous` |
| 各境界点での局所正則凸性 | `domain_iff_local` | `domain_of_local` |
| 補集合への距離の負の対数 | `domain_iff_log_distance` | `domain_of_log_distance` |
| 正則境界での Levi 条件 | `domain_iff_levi` | `domain_of_levi` |

Levi 条件との同値では、境界の近くで Ω が定義関数の負側であることと、各境界点の C² 級の局所定義関数を使います。`levi_of_smooth` は滑らかな定義関数の仮定から移るための補題です。Levi 形式は複素接空間上で評価します。

各直接適用は連接層に対する大域切断による茎の生成と II.3.61 の正次数消滅を与えます。コンパクト集合近傍で有限個の共通切断を得るには `domain_compact_of_levi` などを用います。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
