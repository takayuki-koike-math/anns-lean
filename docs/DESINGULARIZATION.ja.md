# III.2.72　抽象的な被約複素空間の特異点解消

ANNS v1.2 p.442。[一般形](../Examples/Desingularization.lean)は `import ANNS.ChapterIII.Desingularization` で使えます。[依存検査](../Verification/DesingularizationAudit.lean)も参照してください。以下では `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution` を省略します。

## 解消の存在を仮定せずに使える場合

```lean
import ANNS.ChapterIII.TowerLocallyHypersurface
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.hypersurface_near_2_72
#check IdentityGluing.Neighbourhoods.isolated_hypersurfaces
#check IdentityGluing.Neighbourhoods.locally_hypersurface_components
#check IdentityGluing.Neighbourhoods.mixed_components
#check IdentityGluing.Neighbourhoods.by_components
#check IdentityGluing.Neighbourhoods.connected_test
#check IdentityGluing.Neighbourhoods.compact_connected_test
```

- [`Marked.hypersurface_near_2_72`](../ANNS/ChapterIII/MarkedHypersurfaceDropResolution.lean) は、被約複素空間の特異集合 S がコンパクトで、S を含む一つの開近傍が複素多様体の超曲面として閉埋め込みできるときに、有限列で解消を与えます。
- [`isolated_hypersurfaces`](../ANNS/ChapterIII/TowerMixedResolution.lean) は S が離散で、各特異点の近傍がそれぞれ超曲面として表示できる場合を扱います。S のコンパクト性は不要です。
- [`locally_hypersurface_components`](../ANNS/ChapterIII/TowerLocallyHypersurface.lean) は、S の各連結成分がコンパクトで、`Marked.LocallyHypersurface R` が成り立つ場合です。各特異点の近傍と周囲の複素多様体は点ごとに選べ、S 全体がコンパクトでなくても構いません。
- [`mixed_components`](../ANNS/ChapterIII/TowerMixedComponents.lean) では S の各点 x で、局所次元が1以下、局所正規交差、または「S のうち x を含む連結成分がコンパクトで、かつ x の近くで超曲面表示をもつ」のいずれかを示します。点ごとに場合が異なってもよく、最初の2条件では成分のコンパクト性は要りません。従来の `mixed_2_72` の孤立超曲面特異点も含みます。

得られる固有改変は正則部分上で同型で、特異集合の被約逆像は単純正規交差です。各相対コンパクトな開集合の上では非自明な段は有限個です。

[`by_components`](../ANNS/ChapterIII/TowerComponentResolution.lean) は一般の被約複素空間での解消を、S の各連結成分全体のある開近傍での解消に帰着します。成分のコンパクト性や解消同士の整合性は不要ですが、各近傍での解消は必要です。

[`connected_test`](../ANNS/ChapterIII/TowerConnectedTest.lean) では、R の開部分空間のうち特異集合が空でなく連結なものについて解消を示せば十分です。S の各連結成分がコンパクトなら [`compact_connected_test`](../ANNS/ChapterIII/TowerOpenCoverTest.lean) により、さらに特異集合がコンパクトな場合に絞れます。[利用例](../Examples/LocalHypersurfaces.lean)には `connected_test` による帰着と III.2.71 を III.2.57 の別証明に渡す例があります。

## 引用と結論

* [BM1, Theorem 1.6, pp.4–6,11]、[BM2]、[Wl, Theorem 2.0.1, Proposition 4.0.2, §4.3, §§5–7] の存在部分を `DesingularizationInput` という命題の引数にした。被約空間であれば大域的な埋め込みを要求せず、非特異な空間からの写像と `Tower` が与えられるとする。逆像の SNC はこの入力には含めない。
* `Tower` では各段階の射と当初の空間への合成、最終空間からの残りの射を可換にする。任意のコンパクト集合 K に対し、十分後の段階では次の射と残りの射がともに特異集合の K の外の部分の上だけで変化し得る固有改変であることをデータに含める。従って、単に各点で有限回しか変化しないという条件より強い。
* `Tower.stable` は相対コンパクト開集合の上で両射がやがて同型になることを、`Tower.locally_finite` は同型でない段階が有限個であることを示す。`remark_2_72` は合成が固有改変となり正則部分の上で同型となることも返す。
* `finite_desingularization` では特異集合 S 自体を K に取る。最終空間からの残りの射も同型になり、有限列で十分である。この段階では III.2.71 は不要。

## 特異集合の逆像を SNC にする

III.2.52 から特異集合の解析性、III.2.163 から被約な定義イデアルの連接性を得る。
`conditions_after` はその拡大イデアルが連接で各連結成分上恒等的に零でなく、台がコンパクトで、逆像の外では単位イデアルになることを保証する。
`resolve_through` は追加した主化の列とその前の列を合成する。

* `compact_space` は空間全体がコンパクトな場合です。解消後の空間も固有性からコンパクトになり、[III.2.71](LOG_RESOLUTIONS.ja.md) を適用できます。
* `resolve_singular` と `remark_2_72_compact` は S だけがコンパクトな場合にも使えます。追加主化の引数 `PrincipalizationWithGluing` には `Marked.principalization_with_gluing` を渡せます。一般形では最初に滑らかにする塔の入力が残ります。
* `resolve_smooth` は既に多様体の場合を恒等写像で解決する。外部の解消入力は一つも要らない。


[局所解消の大域化](LOCAL_RESOLUTION_DESCENT.ja.md) の `PrincipalizationInput.remark_2_72_compact` には `Marked.principalization_input` を渡せます。特異集合が離散な場合、`IdentityGluing.Neighbourhoods.isolated_germs` は各特異点の近傍で滑らかな空間に至る有限列があれば十分であることを示します。


局所次元 1 以下の被約複素空間では、[正規化写像を点ブローアップの塔に分解する定理](CURVE_RESOLUTION_TOWER.ja.md) を使えます。無限個の特異点があっても一般の解消の存在を仮定しません。
