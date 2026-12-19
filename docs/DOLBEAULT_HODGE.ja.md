# III.2.120　Dolbeault 複体の Hodge 分解

ANNS v1.2 pp.471–472。入口は `import ANNS.ChapterIII.DolbeaultHodge`。
[利用例](../Examples/DolbeaultHodge.lean) と [依存検査](../Verification/DolbeaultHodgeAudit.lean)。

## 使い方

`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge` で以下が使える。

* `theorem_2_120 g h p q` は (176) の核の有限次元性、完全形式と余完全形式との直和、三組の L² 直交性、調和代表の一意存在をまとめる。コンパクトな純次元複素多様体と二つの滑らかな Hermitian 計量だけでよい。任意階数、次元 0 を含む。両端では `exact_zero`、`coexact_top` が該当する像の消滅を与える。
* `decompose` は任意の滑らかな形式を三項の和に表示する。`previous` は次数 0 で零、正次数で ∂̄。`dagger_mixed` は余完全項を作る作用素が III.2.105 の形式随伴であることを表す。
* `harmonicIso` は調和形式から `Dol` への複素線形同型。写像の値は `harmonicIso_class` で確認できる。隣の名前空間の `Dolbeault.harmonicSheaf` は `Tangent.omegaEncoding` 等の表示を使って II.3.61 の層コホモロジーを直接返す。

## 証明の経路

1. `DisplayProbe.LaplaceChart` では ∂̄ と星作用素を用いた随伴の両方に実座標での積の微分則を適用する。一次以下の係数も含めて I.8.31 の各成分の式を作り、`intertwine` で (176) と一致させる。`Bidegree.FiberHodge.sharp_spec` と `laplace_metric_symbol` が主記号の係数 −|ξ|²/2 を与える。
2. `regular_probes` は I.8.31 の `ANNS.EllipticLocal.regular_of_duality` を使う。局所テストのゼロ延長の連続性、実座標の Lebesgue 測度、体積密度込みの Gram 行列の逆とその滑らかさを照合する。`global_regular` では 1 の分割で局所密度を大域的な滑らかな形式に戻し、`box_regular` で分布解の正則性を得る。
3. `ANNS.ChapterIII.FrechetHodge` は一般の複体に使える。閉形式の L² 閉包への直交射影が滑らかさを保つことを分布正則性から導く。I.6.48 の転置と閉グラフ定理を組み合わせ、コホモロジーの双対を調和形式で表し、余完全項も得る。
4. 原文の I.8.32 を用いた経路の代わりに、有限次元性には独立に証明済みの Oka の Cartan–Serre 有限性と III.2.116 を使用した。`Dolbeault.sheafComparison` で定数の作用まで照合し、`finiteDol`、`hausdorffTop`、`closedRange` を得る。これらは III.2.121(i) にも使える。

有限次元性を経る宣言では Oka の `IsStein.cartan` と `domain_theoremB` を経由する。解析部分の `box_regular` はこの二つから独立。いずれも新しい外部入力はない。
