# III.2.136　式 (191) の一様補間

`import ANNS.ChapterIII.KodairaUniformInterpolation` から `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191` を使います。[利用例](../Examples/KodairaUniformInterpolation.lean) には指定した二点で 0 と 1 を取る切断と、指定した芽に一次まで一致する切断があります。

## 結論と仮定

コンパクト Hausdorff な複素多様体上で、直線束 L とその正の計量を与えると、ある m₀ 以上の全ての m で `Interpolates (HolBundle.Line.power L m)` が成り立ちます。`pair` は相異なる二点での任意の値、`jet` は局所環を極大イデアルの二乗で割った商への全射性です。局所枠はそれぞれ自由に指定できます。空な場合、零次元、次元が一定でない場合も含みます。

## 証明

1. `productMetric_curvature`、`power_curvature` が局所枠のテンソル積と曲率の加法性を与えます。逆標準束の計量の負の寄与を、正の計量と相対固有値の連続性から一様に抑えます。
2. `PolePatch` の各座標近傍では中心 p を動かす間も一つのカットオフ χ を固定します。平滑化した重みは χ²(n+j) log(|t|²+∑|zᵢ−pᵢ|²) です。χ が 1 の領域では多重劣調和性、台の外では局所的にゼロ、残る領域では中心の集合と離れたコンパクト集合上の複素 Hessian の連続性を使います。これで中心と t に共通の曲率下限を得ます。
3. `weight_integrable` は任意の束の表示での局所可積分性、`limit_ae` は一点が体積零であることを使う収束です。実数値の代表元は極だけで値を 0 とします。`has_poles` が有限被覆から全点共通の下限を作ります。二点を扱うときは各極の重みを加えます。二点間の距離の下限は要りません。
4. [III.2.135 の単調近似版](NADEL_VANISHING.ja.md) と [台の有限な商層による補間](KODAIRA_INTERPOLATION.ja.md) を適用します。`formula_191_positive` が正の固定次元の場合です。`AlongOpen` は開部分への制限とテンソル冪を同じ局所枠で比較します。次元ごとの開閉部分からのゼロ延長では局所環の同型が極大イデアルの二乗を移すことも確認しています。

原文は ANNS v1.2 pp.483–485、式 (189)–(191) です。ここまでで正の計量から両全射性を導出しました。これを使って [小平埋め込み定理](KODAIRA_EMBEDDING.ja.md) の順方向を導き、逆方向も証明しています。
