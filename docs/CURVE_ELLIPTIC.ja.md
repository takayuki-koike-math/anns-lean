# III.2.178　平面による一意化と楕円曲線

[最小用例](../Examples/CurveElliptic.lean) ・ [証明の依存検査](../Verification/CurveEllipticAudit.lean) ・ [球面型と正値性](CURVE_POSITIVITY.ja.md)

```lean
import ANNS.ChapterIII.CurveElliptic
open ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.CurveIndex TranslationCurve
#check plane_of_genus_one
#check lemma_2_178_one
#check genus_one_iff_elliptic
#check genus_gt_one_of_disk
#check lemma_2_178_disk
```

## 種数 1

コンパクト連結 Riemann 面の点 x を指定すると、`plane_of_genus_one b x h` が 0 を x に送る複素平面からの被覆写像を与えます。正則性には射影と局所逆の両方を含みます。`lemma_2_178_one b hp` は既に与えられた任意の単連結被覆にも適用できます。被覆の複素構造は III.2.3(ii) で構成したものです。

式 (219) と Riemann–Roch から、種数 1 と標準束が正則な大域枠を持つことの同値が従います。枠を局所的に積分し、差が局所定数になることとコンパクト性から一様な半径で平行移動します。時間を 2 の冪で割り、反復回数を同じだけ増やす方法が十分な細分以後に安定するので、大域的な加法作用を得ます。軌道が開であることと連結性から作用は推移的です。周期群が離散であることを示したうえで、mathlib の商被覆の定理を適用します。

## 商との照合

`IsElliptic A` は複素平面の実 2 次元を張る離散格子 Λ に対し、既存の `FiberExpansion.Elliptic.model Λ` と A が双正則同型を持つことです。一般の平面被覆について、持ち上げの一意性と自己双正則写像のアフィン性から被覆変換が平行移動になることを証明します。商のコンパクト性から `IsZLattice ℝ` が従います。`period_iso` は各複素数の剰余類の像が元の射影と一致することも返します。種数の計算では既存の格子モデルの標準束と第一 Betti 数を利用します。ここでは任意の格子を許し、周期の基底 1, τ をデータに要求しません。

## 円板型と一意化定理

ANNS v1.2, pp. 515–517 の III.2.176、III.2.178 と式 (219) に対応します。コンパクトな場合の一意化、球面型・平面型の必要十分条件、円板型なら種数 > 1 という向きに一意化定理の仮定はありません。最後の向きは複素平面から円板への正則写像の定数性を使います。

`CurveIndex.lemma_2_178_disk` は `OpenUniformization` を引数として残す中間結果です。[一意化定理](UNIFORMIZATION.ja.md) でこの命題を証明しました。`import ANNS.ChapterIII.Uniformization` で `ANNS.ChapterIII.Uniformization.lemma_2_178_disk b hp` を使えば、種数 > 1 と円板被覆の同値が一意化の追加仮定なしで得られます。
