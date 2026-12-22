# III.2.71・72　曲線上の主化と正規化

ANNS v1.2 pp.441–442。入口は `import ANNS.ChapterIII.CurvePrincipalization` です。名前空間は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Curve` です。[利用例](../Examples/CurvePrincipalization.lean) と [依存検査](../Verification/CurvePrincipalizationAudit.lean) を参照してください。

## 滑らかな曲線

`h : IsComplexManifold R`、`b : PureDim R 1`、`hi : I.IsCoherent`、`hn : NonzeroOnComponents I` を使います。

- `resolve h b hi hn` は全空間上の恒等射を対数解消にします。`local_construction` は任意の開集合上で長さ 0 の列を与え、`theorem_2_71` は任意の部分集合に対して全空間を近傍として選べることを示します。
- `formula h b hi hn` は式 (168) を満たす有効 Cartier 因子とその一意性を与えます。`monomial` は各零点で単項式による表示を与えます。元のイデアルを使うため、重複度も保存されます。

茎が一次元の整閉 Noether 局所整域であることを使い、mathlib の Dedekind 整域の結果から主イデアル性を得ます。台の補集合の稠密性と連接性で近傍に移り、可逆性を得ます。各 Weil 素因子が一点であることと局所有限性から、台の単純正規交叉を示します。

## 被約曲線

`r : IsComplexSpace R`、`hr : Reduced R`、`hd : ∀ z, localDim R z = 1` のもとで、`remark_2_72 r hr hd` は正規化を使い、滑らかな空間からの固有改変、正則部分上の同型、特異部分の逆像の単純正規交叉を同時に与えます。コンパクト性は不要です。`pull` は単位イデアルとなる点が稠密な任意の連接イデアルに使えます。`centers` と `finite_centers` は局所次元が 1 以下なら特異点が離散的でコンパクト集合上有限であることを示します。

これらの曲線の結果は一般の主化や特異点解消の定理に依存しません。さらに局所次元 1 以下では、[正規化を点ブローアップの塔に分解](CURVE_RESOLUTION_TOWER.ja.md)できます。[任意次元の主化](LOG_RESOLUTIONS.ja.md)と、[解消塔の存在を証明した範囲](DESINGULARIZATION.ja.md)も参照してください。
