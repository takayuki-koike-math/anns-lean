# III.2.155–157・165　強 1 完備性と消滅

入口は `import ANNS.ChapterIII.SteinVanishing` です。[利用例](../Examples/SteinVanishing.lean) と [依存・公理検査](../Verification/SteinVanishingAudit.lean) を用意しています。

### 有限局所自由層とベクトル束

`ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155` は、III.2.151 の `QComplete (example_2_31_i m) .strong 1` と有限局所自由性から、II.3.61 での正次数消滅を与えます。この部分は階数が成分で変わる場合も含みます。

`A : Atlas X` と `b : A.Pure n` を固定し、`h` を上と同じ強 1 完備性、`E : HolBundle.Object A r` を正則ベクトル束とします。

| 呼び出し | 結論 |
| --- | --- |
| `theorem_2_155_forms b h E p q` | 滑らかな形式による (p,q+1) 群が零 |
| `theorem_2_155_currents b h E p q` | カレントによる同じ消滅 |
| `solve b h E v hv` | 閉形式 v に対して ∂̄u = v となる u の存在 |
| `solve_currents b h E v hv` | カレントでの解の存在 |

本文の消滅を、証明済みの Stein 性の判定、III.2.165 と Dolbeault の同型から導きます。Stein 多様体であることから始める場合は `SteinDolbeault.forms` と `SteinDolbeault.currents` を直接使えます。

### 被覆と複素空間

`ComplexGeometry.AnalyticGeometry.Bump.complete_leray` は連接層で III.2.156 を与えます。`Bump.ball_cover` は閉包の近傍まで座標を取れる可算局所有限被覆を構成します。球は座標モデルの積ノルムによる多重円板です。任意の座標球被覆には `Bump.balls_leray` を使います。

`QConvexity.strong_one_stein` は特異点と非被約構造を許して III.2.157 直後の同値を与えます。`Exhaustion.cartan_of_complete` は元の構造層で茎の生成と正次数の消滅を同時に示します。応用として `QConvexity.RealModel.surface_stein` が III.2.154 の開 Riemann 面を、`GrauertTorus.counterexample` が III.2.190 の弱 1 完備性と強 1 完備性の相違を扱います。

原文の番号から全宣言を探すには [索引](CHAPTER_III_LOOKUP.md) を利用できます。Oka 側との分担、ファイル単位の対応と固定版は [接続の記録](OKA_CONNECTIONS.ja.md) にあります。
