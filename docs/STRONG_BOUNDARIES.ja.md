# III.2.158–160・175　強擬凸境界の拡大と有限性

入口は `import ANNS.ChapterIII.StrongBoundaries` です。[利用例](../Examples/StrongBoundaries.lean) と [依存・公理検査](../Verification/StrongBoundariesAudit.lean) を用意しています。

主な名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump` です。係数が閉包のある近傍で与えられるときは、その近傍を周囲の多様体に取ります。

| ANNS | 宣言 | 適用の手順 |
| --- | --- | --- |
| 158 | `StronglyPseudoconvex.bumping` | 強擬凸境界の局所定義関数、相対コンパクト性、空でない境界、閉包の指定近傍から開始 |
| 159 | `Expansion.restriction_step`、`Expansion.restriction_final` | 構成した拡大列の一段と合成の両方を扱う |
| 160 | `StronglyPseudoconvex.locally_free` | 有限局所自由係数で適用 |
| 175 | `StronglyPseudoconvex.finite` | 連接係数で適用 |

`bumping` は定義関数に付随する管状近傍、有限個の座標球、領域の列を与えます。`Expansion` に境界の被覆、各段の強擬凸性、変化が球に収まる条件と交叉の強 1 完備性が入っています。III.2.159 では正次数で全射、二次以上で全単射を得ます。

III.2.160 と III.2.175 の結論は II.3.61 の右導来コホモロジーに対する有限次元性と Hausdorff 性です。`finite_leray` が有限 Leray 被覆を与え、`quotient` が各有限 Leray 被覆で商位相の一致を示します。位相のもとになる切断の空間には [III.2.166](COHERENT_TOPOLOGY.ja.md) を用います。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
