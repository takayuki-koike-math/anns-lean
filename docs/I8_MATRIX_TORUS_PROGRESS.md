# 行列係数・弱接続のフレーム変換・トーラスのエネルギー公式 — v0.36.0

This document preserves the **v0.36.0 historical scope**. The current v0.37.0 results and remaining work are recorded in [the regularity/de Rham review](I8_REGULARITY_DERHAM_PROGRESS.md). Statements of remaining work below refer to that earlier snapshot.

Chapter I に18モジュール・134個の明示的宣言と利用例3件を追加しました。I.8.29–33とmini-exercise I.8.38の依存部分を進めた版です。**I.8全体およびこれらの一般的な主張全体は、まだ完成していません。** 今回、新しく完了扱いにした番号付き項目・問題はありません。適用済みの数学的外部入力は0件です。

## I.8.38(iii)：実際のトーラス上のエネルギー

ANNS v1.2、Appendix pp.850–851の等式を、周期1の円周の積とその正規化Haar測度で証明しました。対象は実際の連続関数で、被覆空間への持ち上げがC∞であるものです。別の測度や抽象的なエネルギー形式を仮定してはいません。

`TorusWirtinger.energy_anns` はANNSの「第1変数が線形」の内積で

`(negativeLaplacian f, f) = 4 * sum_j ||dbar_j f||_L2^2`

を与えます。`gradient_norm_eq_four_dbar` は実・虚座標の全方向微分の二乗ノルム和が右辺と一致することを与えます。

| 証明の段階 | 公開API |
| --- | --- |
| Haar積分の平行移動不変性から、微分の積分が0となることを導く | [TorusInvariantDerivative](../ANNS/ChapterI/TorusInvariantDerivative.lean) |
| 実際の被覆上の微分を商空間へ降ろす | [TorusSmoothDerivatives](../ANNS/ChapterI/TorusSmoothDerivatives.lean) |
| 微分の交換、積則、複素共役との交換 | [TorusDifferentialAlgebra](../ANNS/ChapterI/TorusDifferentialAlgebra.lean) |
| 実際のHaar L²内積における部分積分 | [TorusIntegrationByParts](../ANNS/ChapterI/TorusIntegrationByParts.lean) |
| ∂、∂̄、負のLaplacianと係数4の等式 | [TorusWirtingerEnergy](../ANNS/ChapterI/TorusWirtingerEnergy.lean) |
| 複素被覆上の古典的∂̄、mathlibのEuclidean Laplacianとの一致 | [TorusComplexDerivatives](../ANNS/ChapterI/TorusComplexDerivatives.lean) |
| (i)–(ii)と同じ周期的畳み込みへの適用 | [PeriodicConvolutionEnergy](../ANNS/ChapterI/PeriodicConvolutionEnergy.lean) |
| 勾配ノルム、ANNSの内積規約、畳み込みの弱微分データ | [TorusGradientEnergy](../ANNS/ChapterI/TorusGradientEnergy.lean) |

AppendixはStokesを使います。この証明ではHaar積分の平行移動不変性と積分下の微分から部分積分を導き、同じ符号と係数4を得ています。`complexCover_negativeLaplacian` により、被覆への持ち上げはmathlibの「2階微分の和」の負号に一致します。

`ComplexTorus.periodize_energy` と `TorusWirtinger.periodize_gradient_energy` は既存の `periodize` に適用します。元の局所弱∂̄の代表元を畳み込んだものが、近似関数の古典的∂̄に一致することも証明済みです。非零の周期関数をEuclidean空間全体でL²とみなす仮定はありません。[利用例](../Examples/TorusComplexEnergy.lean)は複素2次元で検証しています。

**残る接続部分：** nativeな商多様体の滑らかな切断とこの被覆上のC∞定義の同一視、ANNSの自明束・計量・幾何学的積分/Laplacianとの接続、および任意のa.e.周期的局所L²代表元からトーラスL²元を作る入口です。したがって問題I.8.38全体はpartialのままです。

## I.8.29–30：行列係数の主部

任意の有限次元実内積空間上で、有限個の複素Hilbert空間値成分を持つ

`P u = A(x) Delta u + C(x) u`

を扱いました。AとCは行列です。各成分は実際のLp元または緩増加分布であり、行列の積と逆による打ち消しも、その分布作用について証明しています。

[MatrixPrincipalLaplacian](../ANNS/ChapterI/MatrixPrincipalLaplacian.lean)の `maximal_domain` は、A、C、および `B*A=1` を満たすBの各成分が有界なtemperate multiplierであるとき、最大L²定義域が成分ごとのBessel H²と一致することを証明します。`maximal_closed` は実際の分布方程式で定義されたグラフの閉性です。逆向きの正則性にはA自身の有界性は不要です。

[MatrixLaplacianEstimate](../ANNS/ChapterI/MatrixLaplacianEstimate.lean)は、グラフの元 `P u=v` から各成分のH²代表元wを構成し、その代表元が元の分布uに等しいことと

`||w_i||_H2 <= ||u_i||_2 + alpha * sum_j b_ij * (||v_j||_2 + sum_k c_jk * ||u_k||_2)`

を証明します。ここで `alpha=|(-(2*pi)^2)^(-1)|`、`b_ij=||B_ij||_infinity`、`c_jk=||C_jk||_infinity` です。評価や定義域の一致を仮定してはいません。

[CoupledPhaseLaplacian](../ANNS/ChapterI/CoupledPhaseLaplacian.lean)は、行が `(exp(i*l(x)), 1)` と `(0, 1)` の具体的な2×2主係数について、逆行列・有界性・multiplier条件をすべて証明します。[利用例](../Examples/MatrixEllipticSystems.lean)は実3次元の2成分系と、一般の3成分系の代表元を使います。

**範囲：** この主部は行列AがLaplacian全体に掛かる形です。方向ごとに異なる行列を持つ一般の主シンボル、任意階数の楕円型作用素、一般の幾何学的随伴定義域、Rellichの局所化、大域的な束への貼り合わせ、Fredholm・Greenの一般結論は残っています。Euclidean空間の閉作用素であることからコンパクト性は導いていません。I.8.29の引用先[Kod] Appendix Theorem 4.1、I.8.30の[Kod] Appendix Theorem 6.1と[Dy] Theorem 15.1 / Remark 15.2についての一般的な残作業は、[出典対応表](I8_ANALYTIC_PROGRESS.md)に保持しています。

## 非自明束：局所弱方程式のフレーム変換

[LocalWeakTestProducts](../ANNS/ChapterI/LocalWeakTestProducts.lean)で、開集合Ω上だけで滑らかな係数aとΩ内のコンパクト台試験関数φから、実際のSchwartz試験関数aφを作りました。aにΩ外での滑らかさや緩増加性は不要です。積の可積分性と微分の式も証明しています。

[LocalWeakDbarProduct](../ANNS/ChapterI/LocalWeakDbarProduct.lean)は、この試験関数から

`dbar(a*f) = (dbar a)*f + a*dbar f`

を局所弱微分の積分による定義で証明します。有限和とa.e.一致にも対応しています。

[LocalWeakFrameChange](../ANNS/ChapterI/LocalWeakFrameChange.lean)は、行列の通常のゲージ則 `dbar A + Lambda*A = A*Gamma` のもとで、弱接続方程式を新しいフレームへ移します。[LocalConnectionGauge](../ANNS/ChapterI/LocalConnectionGauge.lean)では `Lambda=(A*Gamma-dbar A)*B` と構成し、`B*A=1` からゲージ則を証明します。係数の連続性と、変換後の局所H¹代表元の存在も結論です。

[BundleWeakFrameChange](../ANNS/ChapterI/BundleWeakFrameChange.lean)は、既存の `CoordinateCover.mixedMatrix`、すなわち本当の束の自明化から得る遷移行列にこの定理を適用します。行列の滑らかさと切断座標の変換は既存の証明を再利用します。[利用例](../Examples/WeakBundleFrames.lean)を追加しました。

**範囲：** この束の定理では、旧フレームの弱方程式を共通の基底座標へ移した形で与えます。その基底座標変換自体の弱微分則、内在的な大域弱接続の構成、一般束の楕円型評価はまだ残ります。v0.35.0で証明した局所補題I.8.39は保持しています。

## 再利用・確認・次の依存関係

`python3 scripts/lookup.py I.8.38`、`I.8.29`、`I.8.30`、`I.8.39` から宣言と出典を検索できます。[定理索引](THEOREM_INDEX.md)と[入力台帳](ASSUMPTIONS.md)にも同じ境界を反映しています。mathlibの固定版のHaar積分、積分下微分、Schwartz試験関数、temperate multiplier、Bessel空間を使っています。

今回の全体検証と独立展開したZIPの再検証は[検証記録](VERIFICATION.md)に記録します。旧800個のANNS/利用例ソース、142個の過去検証ファイル、v0.35.0 ZIP、Round84の引き継ぎ原本と994個のソースハッシュを保存します。

次は一般の主シンボルの局所評価、Bessel空間と既存チャートSobolev空間の比較、弱作用素の基底座標変換・大域化が主要な依存関係です。その後にI.8.37/40の高階局所bootstrapと滑らかな代表元、I.8.48(iii)の動径ホモトピー、de Rham・Hodge理論が続きます。章末問題I.5/I.6のAppendix対応と未解決の依存関係も維持しています。三角形分割は承認済み・未適用のままです。
