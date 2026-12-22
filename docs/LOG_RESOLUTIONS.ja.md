# III.2.71 と式 (168)　連接イデアルの対数解消

ANNS v1.2 pp.441–442。複素多様体上の連接イデアルが、どの連結成分でも恒等的に零でないとします。次元を問わず、指定したコンパクト集合の近傍で対数解消が得られます。

```lean
import ANNS.ChapterIII.MarkedPrincipalizationInput
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.theorem_2_71
#check Marked.principalization_input
#check Marked.compact_support
#check LogResolution.formula_168
#check LogResolution.exceptional
```

以下では `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution` を省略します。

## 何を仮定するか

一般形の入口は [`Marked.theorem_2_71`](../ANNS/ChapterIII/MarkedLogResolution.lean) です。イデアルが単位イデアルにならない集合の上で、滑らかな閉中心に沿う有限列を構成します。得られる空間は非特異で、合成は台の外で双正則な固有改変です。拡大イデアルは可逆で、零集合と例外集合を合わせて単純正規交差になります。

[従来の `theorem_2_71`](../ANNS/ChapterIII/PrincipalizationInput.lean) は本文が [BM1, Remark 1.8, Theorem 1.10]、[Wl, Theorem 2.0.3] から引用する局所構成を `PrincipalizationInput` という引数にしています。ここに [`Marked.principalization_input`](../ANNS/ChapterIII/MarkedPrincipalizationInput.lean) を渡せます。[従来の利用例](../Examples/LogResolutions.lean)と[依存検査](../Verification/LogResolutionsAudit.lean)も参照してください。

* `BlowsUp I π` は [GM, §3, Lemmata 3.1, 3.5, 3.6] の普遍性による判定条件。`BlowsUp.unique` は基底上の一意同型を与える。可逆イデアルや滑らかな余次元 1 の中心なら同型になる。任意のイデアルのブローアップをここで構成したわけではない。
* `Stage` の点の場合は III.2.15 で作った写像を使える。`Steps.chart` は選んだ中心座標を明示する形。一般の中心では滑らかさ、被約な定義イデアルに対する普遍性、中心の外で同型な固有改変であることを要求する。二つの構成の普遍性による同一視は仮定しない。
* `Steps π A n` は各時点で指定集合 A の逆像に含まれる中心だけを使う。同型の挿入には段数を課さない。`Steps.over`、`LogResolution.off` で合成の固有性、全射性、補集合の開制限の同型を得る。

## 等式を使う

* `extendIdeal` は引き戻した局所切断で生成するイデアル。茎、台、合成を `extended_stalk`、`extend_support`、`extend_comp` で計算する。冪や重複度は保存して扱う。
* `invertible_iff_local` と `correspondence` は可逆イデアル層と有効 Cartier 因子を対応させる。局所基底を正則元へ移す際に必要な消去律も証明した。周囲が非被約な場合にも使える。
* `principalization_cartier` と `LogResolution.cartier` で式 (168) とその台の SNC が得られる。この経路は大域的な既約成分分解を使わない。`theorem_2_71` と `LogResolution.formula_168` は Weil 因子の表示も返し、こちらは III.2.45 経由で `Oka.Stein.IsStein.cartan` を参照する。
* `LogResolution.support` は台が零集合の逆像に等しいこと、`LogResolution.exceptional` は局所同型でない点もこの台に含まれ、和集合が SNC であることを示す。`monomial_opens` は局所座標に移してすべての小さい開集合でのイデアルの等式を与える。

## 適用範囲

`nonzero_iff` は連結成分ごとの条件と台の補集合の稠密性を比較する。
`unit_log`、`resolves_snc` は恒等写像でよい場合、`zero_excluded` は空でない基底上の零イデアルの除外を扱う。
台がコンパクトなら、多様体自体が非コンパクトでも `Marked.compact_support` が全体で有限列を与えます。従来の補題の引数 `PrincipalizationWithGluing` には `Marked.principalization_with_gluing` を渡せます。一般の非コンパクトな台に対して大域的な有限列が常に存在するとは主張しません。

[局所解消の大域化](LOCAL_RESOLUTION_DESCENT.ja.md) に、恒等写像との貼り合わせ、孤立点での主化、開部分への制限と局所存在との同値をまとめています。


曲面上での点ブローアップによる構成は [III.2.71・式 (168)](SURFACE_RESOLUTION.ja.md) にまとめました。
