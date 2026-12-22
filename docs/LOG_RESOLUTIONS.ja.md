# III.2.71 と式 (168)　連接イデアルの対数解消

ANNS v1.2 pp.441–442。入口は `import ANNS.ChapterIII.LogResolutions`。
[利用例](../Examples/LogResolutions.lean) と [依存検査](../Verification/LogResolutionsAudit.lean)。
以下では `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution` を省略する。

## 何を仮定するか

本文が証明を引用する [BM1, Remark 1.8, Theorem 1.10]、[Wl, Theorem 2.0.3, §4.1, §§5–7] の局所構成が `PrincipalizationInput`。
連接性と各連結成分上で恒等的に零でないことを満たすイデアルに対し、指定されたコンパクト集合の開近傍で `LocalConstruction` を与える。
その中身は、非単位点の上の滑らかな閉中心に沿う有限列、出力の非特異性、拡大イデアルの可逆性と零集合の単純正規交叉性（SNC）である。
これは引数として渡す命題であり、存在証明はここに含めていない。固有改変であること、因子との等式や一意性、局所座標での単項式表示は後から導く。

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
`compact_resolution` は基底全体がコンパクトなら上の局所入力だけで足りる。
`compact_support` は台だけがコンパクトな場合。III.2.72 の恒等写像との貼り合わせを含めた `PrincipalizationWithGluing` を使い、`local_input` で局所版も得られる。
一般の非コンパクト空間上で一つの有限列が常に存在するとは主張しない。


[局所解消の大域化](LOCAL_RESOLUTION_DESCENT.ja.md) で `PrincipalizationInput.withGluing` を証明したので、台だけがコンパクトな場合も局所入力から貼り合わせまで行えます。孤立点での主化、任意の開部分への制限、局所存在との同値も参照してください。


曲面上での点ブローアップによる構成は [III.2.71・式 (168)](SURFACE_RESOLUTION.ja.md) にまとめました。
