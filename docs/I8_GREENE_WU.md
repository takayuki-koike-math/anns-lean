# Chapter I §8 の定理を引用する

ANNS v1.2 の I.8.1 から I.8.68 まで、全 68 項目が v0.46.0 の索引で証明済みです。うち 7 項目は mini-exercise です。各項目で扱う対象、仮定、定義の選び方は [定理索引](THEOREM_INDEX.md) の各番号の記述と Lean の定理文で確認できます。本文中の番号のない記述や参考文献の全命題はこの件数に含めていません。

## I.8.66 を使う

```lean
import ANNS.ChapterI.GreeneTheorem

#check ANNS.GreeneWu.embedding
#print axioms ANNS.GreeneWu.embedding
```

[主定理](../ANNS/ChapterI/GreeneTheorem.lean)と[利用例](../Examples/GreeneWuTheorem.lean)を参照してください。ANNS v1.2 の印刷頁 190、引用先は [Greene–Wu, p. 231](https://www.numdam.org/item/10.5802/aif.549.pdf#page=18) です。

* 入力は実次元 `n ≥ 2` の滑らかな多様体、滑らかなリーマン計量、Hausdorff 性、第二可算性、連結性と非コンパクト性です。接空間上の計量を mathlib の `RiemannianBundle` で渡します。計量の完備性や三角形分割の指定は不要です。
* 結論の写像は `f : M → Fin (2*n+1) → ℝ` です。`IsProperMap f` と `Manifold.IsSmoothEmbedding` を同時に得られます。各成分には `ANNS.GreeneWu.FlatLine.Harmonic` が付きます。
* `FlatLine.Harmonic` は、滑らかで、適合する被覆が存在し、どの適合被覆についても自明な平坦複素直線束の次数 0 の Hodge ラプラシアンの核に入るという条件です。`FlatLine.harmonic_scalar` で実スカラーの方程式に移れます。初めからスカラー表示が必要なら `ANNS.GreeneWu.scalar_embedding` を使えます。

## 証明を部分的に再利用する

以下の名前には `ANNS.GreeneWu.` が付きます。[座標と近似の例](../Examples/HarmonicAtlasRunge.lean)、[作用素の比較例](../Examples/FlatLineLaplacian.lean) も利用できます。

| 目的 | 入口 | 内容 |
| --- | --- | --- |
| 局所調和座標 | [Beltrami.harmonic_coordinates](../ANNS/ChapterI/GreeneCoordinatesAtlas.lean) | 指定した点を含む極大アトラスのチャートで、各成分が定義域上で調和。連結性と非コンパクト性は不要。 |
| 基準チャートでの一次微分の指定 | [Beltrami.harmonic_chart](../ANNS/ChapterI/GreeneMetricEquation.lean) | 座標変換の微分を指定点で恒等写像にする。局所 Poisson 方程式、点に台を持つ汎関数、逆関数定理を使用。 |
| Laplace–Beltrami 作用素 | [FlatLine.laplace_real](../ANNS/ChapterI/GreeneLineLaplacian.lean) と [FlatLine.laplace_complex](../ANNS/ChapterI/GreeneLineComplex.lean) | 非負符号のスカラー作用素と次数 0 の Hodge 作用素を点ごとに比較。実関数と複素関数に対応。 |
| Runge 近似 | [Beltrami.runge](../ANNS/ChapterI/GreeneRungeGlobal.lean) と [FlatLine.runge](../ANNS/ChapterI/GreeneLineRunge.lean) | コンパクト集合 `K` に `NoHoles K` を仮定し、近傍の調和関数を任意の正の誤差内で大域調和関数により一様近似する。 |
| 被覆 | [colours](../ANNS/ChapterI/GreeneColours.lean) | Hausdorff 次元の評価、Baire の定理、I.8.44 を用いて必要なコンパクト集合族を n+1 色で構成。 |

Greene–Wu §1、補題 2 と補題 10 は証明の対応を追うための出典です。Runge 近似では I.8.40 の正則性、I.8.65 の一意接続、Hilbert 空間の直交補空間、内部評価を使い、補集合の穴を埋めたコンパクト集合の増大列に沿って近似します。これらを [従来の条件付き構成](../Examples/GreeneWu.lean) に渡すための局所解、近似、被覆をすべて Lean 内で構成しました。[外部数学入力の台帳](external-inputs.json)は空です。

## 演習と Appendix

下表は印刷頁です。右列は最初の参照先を一つずつ挙げています。複数の設問を含む場合は、プロジェクトのルートで `python3 scripts/lookup.py I.8.38 --lean` のように番号を指定すると、短い候補一覧が表示されます。章末問題も同様に `I.Ex.6` などを指定できます。

| 番号 | 本文 | 解答 | Lean の参照先 |
| --- | ---: | ---: | --- |
| I.8.1 | 111 | 845 | `ANNS.SmoothSlices.regular_fiber` |
| I.8.3 | 113 | 846 | `ANNS.NormalGeometry.integral_iff_geodesic` |
| I.8.10 | 122 | 847 | `ANNS.HessianCoordinateChange.matrix_congruent` |
| I.8.11 | 122 | 848 | `ANNS.TorusHeight.embedded_torus` |
| I.8.38 | 154 | 849 | `ANNS.ComplexTorusNative.smoothMollify_original_data` |
| I.8.48 | 165 | 851 | `ANNS.AngularForm.omega_closed` |
| I.8.59 | 178 | 853 | `ANNS.EuclideanHodge.miniExercise_I_8_59` |
| I.Ex.1 | 204 | 862 | `ANNS.RootContinuity.Rouche.lemma_1_3_rouche` |
| I.Ex.2 | 204 | 864 | `ANNS.ChapterI.exercise_2` |
| I.Ex.3 | 204 | 866 | `ANNS.ChapterI.exercise_3` |
| I.Ex.4 | 205 | 866 | `ANNS.ChapterI.exercise_4_i` |
| I.Ex.5 | 205 | 868 | `ANNS.SpherePointCurrents.exists_primitive_iff` |
| I.Ex.6 | 205 | 869 | `ANNS.SphereDifference.constant_cokernel` |
| I.Ex.7 | 205 | 870 | `ANNS.HolomorphicFunctionRing.not_noetherian` |

## 検証と対象範囲

[検証記録](VERIFICATION.md)と[仮定の記録](ASSUMPTIONS.md)を参照してください。この版の短い候補一覧は §8 全項目、第 I 章章末問題全問、I.9.1 の計 76 項目です。出力される 268 件の `#check` を、それぞれの `import` とともに検証しました。第 I 章のほかの節には未実装部分が残っています。
