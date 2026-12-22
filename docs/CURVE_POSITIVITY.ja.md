# III.2.176–178　コンパクト Riemann 面の射影性と球面の判定

[利用例](../Examples/CurvePositivity.lean) ・ [依存検査](../Verification/CurvePositivityAudit.lean)

```lean
import ANNS.ChapterIII.CurvePositivity
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
#check theorem_2_177
#check positive_iff_integral
#check projective_equations
#check theorem_2_176_compact
#check lemma_2_178_zero
```

## III.2.177

`(theorem_2_177 b).1` は種数 g のコンパクト Riemann 面の射影空間 ℙ^{g+1} への固有埋め込みです。`(theorem_2_177 b).2 L` は正の Hermitian 計量の存在と整数値の次数が正であることの同値です。種数には h⁰˒¹ を使います。Chapter I の種数モデルとのホモトピー同値があるときは `genus_eq` が両者を結びます。

| 利用したい結論 | 宣言 |
| --- | --- |
| deg L ≥ 2g+1 なら非常に豊富 | `very_ample_high` |
| 2 点の値の指定、1 点での 1 次ジェットの指定 | `interpolation_high` |
| n > g に対する ℙⁿ 内の斉次方程式 | `projective_equations` |
| 任意の計量での (196) の積分による正値性判定 | `positive_iff_integral` |

ANNS v1.2 pp. 516–517 の結論を、Exercise III.2 の Riemann–Roch 公式を先に使って導きます。有効 Cartier 因子 x+y のイデアルを各茎で計算し、x=y の場合には極大イデアルの平方を得ます。次数から H¹ の消滅を示し、式 (191) と小平埋め込みの逆向きを適用します。次数が 0 以下なら、非零切断を持つ直線束は自明で、大域切断の次元は高々 1 です。したがって非常に豊富な冪は存在できません。ここでの証明に一意化定理の入力はありません。

## III.2.176 と III.2.178 のコンパクト普遍被覆の場合

第一 Betti 数を基本群から ℂ の加法群への指標で読み、Hodge 分解を使います。単連結なら種数は 0 なので、次数 1 の完備線形系が射影直線への固有埋め込みを与えます。両側の次元が等しく、像が開かつ閉になるので双正則です。逆に射影直線の単連結性は、2 枚のアフィンチャートと共通部分の道連結性から示します。

`lemma_2_178_zero b hp` の hp は実際の被覆写像の条件です。全空間に III.2.3(ii) の複素構造を入れます。普遍被覆がコンパクトならファイバーは有限で、道の持ち上げにより基本群も有限です。`finite_pi1_iff` と `genus_zero_iff_compact_cover` が種数 0 との同値を与え、`cover_of_genus_zero` は指定された射影が双正則同型になることを示します。標準束の次数は `canonical_degree` と式 (219) に対応します。

種数 1 の平面による一意化と円板型の判定は [楕円曲線と被覆](CURVE_ELLIPTIC.ja.md) に続きます。
