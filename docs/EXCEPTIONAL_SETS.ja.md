# III.2.183–188　例外集合、Remmert 簡約と排尽関数

入口は `import ANNS.ChapterIII.ExceptionalSets` です。[利用例](../Examples/ExceptionalSets.lean) と [依存・公理検査](../Verification/ExceptionalSetsAudit.lean) を用意しています。

主な名前は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` 以下です。

* III.2.183 の `Contraction.IsContraction` は正規 Stein 空間への収縮、構造層の自然同型、補集合上の同型を含みます。強 1 凸性から構成する定理は [ConvexSpaces](CONVEX_SPACES.ja.md) の `Bump.contraction` です。
* III.2.184 の `Contraction.remmert_general` は非被約も含む正則凸複素空間に適用できます。`remmert_unique` は簡約の射を保つ同型の一意性と、全大域正則関数の値が一致する同値類が連結なファイバーになることを含みます。
* III.2.185 の `Exhaustion.exhaustion` は被約複素空間から強 1 完備な複素空間への固有射を使い、有限集合の外で同型なら、その逆像をちょうど零点集合とする (222) の排尽関数を構成します。正の高さの劣位集合が近傍基をなすことも示します。
* III.2.186 では `Exceptional.Candidate` が非空コンパクト解析的集合と既約成分の正次元性を指定します。`Exceptional.IsExceptional` が収縮先までを含む定義、`Exceptional.iff_basis` が一次コホモロジーの有限性に基づく近傍基による判定です。

`Exhaustion.criterion` と `Exhaustion.rossi_levels` は近傍上の有限性や特定の収縮を入力に取る中間結果です。本文の仮定からこれを導く III.2.187・188 の使い方は [強 1 凸性からの帰結](CONVEX_SPACES.ja.md) にまとめています。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
