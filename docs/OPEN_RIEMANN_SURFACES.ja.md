# III.2.176–179　普遍被覆による分類と古典関数論

ANNS v1.2 pp.515–518。入口は `import ANNS.ChapterIII.OpenRiemannSurfaces` です。[利用例](../Examples/OpenRiemannSurfaces.lean) と [依存検査](../Verification/OpenRiemannSurfacesAudit.lean) が付属します。無番号の段落は直前の一意化定理と直後の近似命題の欄から引けます。

## 普遍被覆を指定せずに分類を使う

`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover` にあります。`A : Atlas X` と `b : A.Pure 1` を取り、X を Hausdorff、第二可算、連結とします。

| 目的 | 宣言 | 内容 |
|---|---|---|
| p.515 の全分類 | `alternatives b` | 射影直線、平面、穴あき平面、正規化格子の楕円曲線、単位円板を普遍被覆に持つ面の五つの場合 |
| 被覆を保った分類 | `classification b hp` | 自分で選んだ単連結被覆の複素構造を使用 |
| 平面被覆 | `zero`、`rank_one`、`rank_two` | 双正則同型と被覆写像の対応を返す |
| 非定数の整曲線の排除 | `hyperbolic_iff b` | 円板被覆を持つことと、すべての正則写像 ℂ → X が定数であることの同値 |
| III.2.178 のコンパクトな場合 | `marked_iff b`、`disk_iff b`、`entire_iff b` | 種数1および2以上の判定 |

普遍被覆は I.7 の懸垂で構成します。複素平面を被覆とする場合、離散周期群が実直線上に入れば実数の離散部分群の分類を適用できます。階数1の生成元を u とすると、対応は z ↦ exp(2πi z/u) です。階数2では整数基底を実基底としても使い、必要なら第2周期の符号を変えます。`rank_two` は Im τ > 0、L = ℤ + ℤτ、E([z]) = p(uz)、E([0]) = p(0) を同時に与えます。ここで E は正規化後の商から X への双正則同型です。τ の一意性は主張しません。

## 開 Riemann 面

`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve` にあります。

- p.515 の `singular b` は正則直線束の同型類から通常の特異 H²(X, ℤ) への加法同型です。III.2.154 と定理 B を使って構造層の正次数を消し、指数完全列 (193) と II.3.81 を適用します。`frame_class` と `singular_apply` が符号を確定します。`steinPicard` は Stein 空間上の層コホモロジー版です。
- pp.517–518 の `mittag_leffler b hc hd n a` は閉離散集合 S の各点で、長さ n と係数 a を独立に指定できます。各局所座標で有理型、S の外で正則、指定主要部を引いた残りが正則という三つの結論です。加法的 Cousin 問題を解くため、台を切る関数は不要です。別の局所座標で用意した有理型の芽を直接渡すには `mittag_leffler_germs`、平面では `plane_mittag_leffler` を使えます。
- p.518 の `weierstrass hc hd n hn` は複素平面での主張です。零点集合がちょうど S となり、各零点の `analyticOrderAt` は指定した正整数です。局所方程式の比を遷移関数に用い、直線束の自明化で大域関数を得ます。

## 平面の Runge 近似

`ANNS.ChapterIII.PlanarRunge` で、`hK : IsCompact K`、`hf : AnalyticOnNhd ℂ f K`、`hε : 0 < ε` を与えます。

- `runge_rational hK hf hε` は多項式 p, q と、K 上で q が消えず誤差が ε 未満という評価を返します。
- `runge_polynomial hK hc hf hε` は `hc : IsPreconnected Kᶜ` のもとで多項式を返します。

証明は連続関数の空間 C(K, ℂ) を用います。K の外の単純極をすべて含む閉部分空間で割り、差商の像に複素変数を掛けます。K の近くでは二階差商、外側ではレゾルベントを使って正則性を示します。無限遠での極限は制限関数の像の負であり、Liouville の定理と原点での値からゼロです。補集合が連結なら、遠方の極に対する級数展開と一致の定理で多項式に帰着します。コンパクト Riemann 面上で極の台を指定する III.2.179 本体は従来の命題を参照してください。
