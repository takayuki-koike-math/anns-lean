# III.2.71　曲面上の主化と曲線の厳密変換

ANNS v1.2, p.441 の定理と式 (168) について、**曲面では原文の条件で解消を構成します。**一般の [主化の存在](LOG_RESOLUTIONS.ja.md) と [解消塔の存在](DESINGULARIZATION.ja.md) は引数に取りません。

```lean
import ANNS.ChapterIII.SurfaceResolution
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

#check surface_2_71
#check surface_neighbourhood
#check compact_surface

#check Chart.step
#check surface_168
#check prepared_2_71
#check isolated_2_71
#check Curve.resolve_curve
#check Curve.resolve_singular_compact
#check Curve.contact_above
#check Curve.resolve_total
#check Curve.resolve_total_compact
```

## 曲面の場合の定理

* `surface_2_71` が主結果です。複素多様体上のどの連結成分でも恒等的に零でない連接イデアル I とコンパクト集合 K に対し、次元 2 の仮定を K と台の交わりでだけ用います。K の開近傍への制限について点ブローアップの有限列、固有改変、台の外での同型、式 (168) の一意な有効因子、全例外集合を含む単純正規交差を得ます。台の還元性・交差型や既約性は仮定しません。
* `surface_neighbourhood` は解消を表す `LogResolution` を直接返します。`compact_surface` は台がコンパクトなら全域で使える形です。後者は局所有限生成と台の補集合の稠密性だけをイデアルに要求します。
* ここでの余長の降下は周囲の次元 2 に依存します。[一般次元の主化](LOG_RESOLUTIONS.ja.md)には `Marked.theorem_2_71` を使えます。

## イデアルの主化

* `surface_168` は、どの連結成分上でも恒等的に零でない連接イデアル I とコンパクト集合 K に対する結果です。K 内で I が単項でない点の周囲の次元を 2 とします。K の開近傍、点ブローアップの有限列、非単項点集合の外での同型と、引き戻しで生成されるイデアルを与える一意な有効因子を構成します。元のイデアルの重複度を保ちます。因子の台についてはこの段階では正規交差性までは結論しません。
* `Chart.step` は弱変換の余長が真に減少することを示します。曲面では階数 1 の因子を分離すると残りは有限余長で、`factorial_bound` が帰納法の出発点を与えます。`Controlled.sequence` は必要な上界とその上界に残る点の個数を順に減らします。
* `prepared_2_71` は K 上の台の各点で周囲が 2 次元で、台の芽が孤立点または正規交差である場合です。例外因子を含む単純正規交差まで示します。`isolated_2_71` は孤立点の場合です。イデアルを根基イデアルとする必要はありません。

## 厳密変換

* `Curve.resolve_curve` は曲面上の任意の超曲面 W とコンパクト集合 K を扱います。初めの特異集合の上に限って点ブローアップを行い、K の逆像では逐次厳密変換が滑らかな曲線になります。特異集合がコンパクトなら `Curve.resolve_singular_compact` で全体を扱えます。Tjurina 数による降下と、一次の局所方程式を座標に取る結果を使います。
* `Curve.contact_above` は滑らかな枝と例外曲線の孤立交点を吹き上げた際の評価です。厳密変換と簡約全逆像の非横断交点では、交点重複度の 2 倍に境界が滑らかなら 1 を加えた数が真に減少します。
* `Curve.resolve_total` は任意の超曲面 W とコンパクト集合 K から、例外曲線を含む W の全逆像が K の上で単純正規交差になる有限列を構成します。W がコンパクトなら `Curve.resolve_total_compact` により全空間で単純正規交差となります。
* 厳密変換だけが滑らかなこと、全逆像と例外因子が合わせて単純正規交差になること、III.2.72 のように特異空間自体を解消することは、個別の命題として扱います。

## 検証と由来

[利用例](../Examples/SurfaceResolution.lean) と [公理・依存検査](../Verification/SurfaceResolutionAudit.lean)を収録しています。曲面の構成が一般の主化や解消塔の存在に依存しないことも検査します。

出典とハッシュは[第III章の記録](CHAPTER_III_SOURCES.json)で確認できます。
