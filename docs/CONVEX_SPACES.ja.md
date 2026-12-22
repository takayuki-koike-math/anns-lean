# III.2.181–183・187–188　強 1 凸性からの帰結

入口は `import ANNS.ChapterIII.ConvexSpaces` です。[利用例](../Examples/ConvexSpaces.lean) と [依存・公理検査](../Verification/ConvexSpacesAudit.lean) を用意しています。

以下の宣言は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump` にあります。`m : IsComplexManifold R` から `h : IsComplexSpace R` は `example_2_31_i m` によって得られます。`s : Exhaustion.StronglyOneConvex h` が III.2.151 の仮定です。

* `convex h m s` が III.2.181 の正則凸性です。`andreotti_grauert h m s q hq` は連接層の正次数の有限性を与え、`strong_iff_first` によって全連接層の一次有限性との同値を得ます。
* `equal_values h m s x` は III.2.182 の同値類のコンパクト性・解析性と連結性を含みます。`contraction h m s` が III.2.183 の収縮、`strong_iff_contraction` が逆方向を含む判定です。被約構造をもつ例外集合は、正次元のコンパクト既約解析的部分集合の合併に一致します。
* `exceptional_iff h m p` は III.2.186 の候補集合に対する III.2.187 の主張です。必要な一次有限性は `degree_one_near` で得られます。
* `rossi h m p t i` は収縮を固定し、`intrinsic_rossi h m s t i` は極大集合から始めます。どちらも (222) の正規化された排尽関数と正の高さを使います。劣位集合上の連接層と正次数を指定すると、十分大きなすべてのイデアル冪で (223) が単射です。`rossi_small` は与えた近傍に収まる劣位集合を選ぶ形です。

III.2.188 の証明で必要な有限性はこの一連の定理から導いています。正則値の選択も不要です。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
