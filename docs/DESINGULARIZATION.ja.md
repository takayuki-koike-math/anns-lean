# III.2.72　抽象的な被約複素空間の特異点解消

ANNS v1.2 p.442。入口は `import ANNS.ChapterIII.Desingularization`。
[利用例](../Examples/Desingularization.lean) と [依存検査](../Verification/DesingularizationAudit.lean)。
以下では `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution` を省略する。

## 引用と結論

* [BM1, Theorem 1.6, pp.4–6,11]、[BM2]、[Wl, Theorem 2.0.1, Proposition 4.0.2, §4.3, §§5–7] の存在部分を `DesingularizationInput` という命題の引数にした。被約空間であれば大域的な埋め込みを要求せず、非特異な空間からの写像と `Tower` が与えられるとする。逆像の SNC はこの入力には含めない。
* `Tower` では各段階の射と当初の空間への合成、最終空間からの残りの射を可換にする。任意のコンパクト集合 K に対し、十分後の段階では次の射と残りの射がともに特異集合の K の外の部分の上だけで変化し得る固有改変であることをデータに含める。従って、単に各点で有限回しか変化しないという条件より強い。
* `Tower.stable` は相対コンパクト開集合の上で両射がやがて同型になることを、`Tower.locally_finite` は同型でない段階が有限個であることを示す。`remark_2_72` は合成が固有改変となり正則部分の上で同型となることも返す。
* `finite_desingularization` では特異集合 S 自体を K に取る。最終空間からの残りの射も同型になり、有限列で十分である。この段階では III.2.71 は不要。

## 特異集合の逆像を SNC にする

III.2.52 から特異集合の解析性、III.2.163 から被約な定義イデアルの連接性を得る。
`conditions_after` はその拡大イデアルが連接で各連結成分上恒等的に零でなく、台がコンパクトで、逆像の外では単位イデアルになることを保証する。
`resolve_through` は追加した主化の列とその前の列を合成する。

* `compact_space` は空間全体がコンパクトな場合。先の空間も固有性でコンパクトになり、[III.2.71](LOG_RESOLUTIONS.ja.md) の局所入力だけで追加主化できる。
* `resolve_singular` と `remark_2_72_compact` は S だけがコンパクトな場合。追加主化については恒等写像と貼り合わせた構成 `PrincipalizationWithGluing` を受け取る。
* `resolve_smooth` は既に多様体の場合を恒等写像で解決する。外部の解消入力は一つも要らない。


[局所解消の大域化](LOCAL_RESOLUTION_DESCENT.ja.md) の `PrincipalizationInput.remark_2_72_compact` で、S のみがコンパクトな場合にも、追加主化は通常の局所入力から適用できます。恒等写像との貼り合わせを利用者が与える必要はありません。特異点が有限なら各点の近傍に与えた SNC 付き解消塔から全体の解消塔を得る `IdentityGluing.Prefix.finite_tower_2_72` も使えます。


局所次元 1 以下の被約複素空間では、[正規化写像を点ブローアップの塔に分解する定理](CURVE_RESOLUTION_TOWER.ja.md) を使えます。無限個の特異点があっても一般の解消の存在を仮定しません。
