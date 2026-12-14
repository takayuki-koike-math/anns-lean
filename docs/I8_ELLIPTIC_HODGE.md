# Chapter I §8　楕円型作用素から調和埋め込みまで

ANNS v1.2 を参照した v0.45.0 の記録です。§8 の番号付き 68 項目のうち 67 項目を証明済みとし、I.8.66 は部分対応としています。§8 の mini-exercise 7 問と Chapter I の章末問題 7 問には既存の証明があります。[番号索引](THEOREM_INDEX.md)で本文のページ、Appendix の解答位置、宣言のソースを探せます。

## 必要な Lean コードを取り出す

プロジェクトのルートで次のコマンドを実行すると、主要な定理だけの import と #check が表示されます。

```sh
python3 scripts/lookup.py I.8.65 --lean
python3 scripts/lookup.py I.8.66 --json
python3 scripts/lookup.py I.Ex.6 --lean
```

たとえば、調和形式の一意接続には次の二つが使えます。

```lean
import ANNS.ChapterI.HodgeContinuation

#check ANNS.SmoothBundle.CoordinateCover.unique_of_eq_on_open
#check ANNS.Hodge.harmonic_unique
```

## 今回証明した範囲

| ANNS | 結論と仮定 | 実際にコンパイルする例 |
|---|---|---|
| I.8.22 | Example I.8.21 の境界付き部分多様体について、任意余次元の半空間切片から向きと境界カレントの符号を照合。分割、被覆、コンパクト増大列の変更で不変。束に値をとる形式と局所可積分な代表の外積を照合 | [境界](../Examples/EmbeddedBoundary.lean)・[外積](../Examples/RegularExteriorAction.lean) |
| I.8.29–31 | コンパクトな基底上、任意の正次数の楕円型作用素。非自明束と変数行列係数を許す。全 Sobolev 指数での評価、正則性、核の同一視と有限次元性 | [評価](../Examples/EllipticApriori.lean)・[正則性](../Examples/EllipticRegularity.lean)・[Rellich](../Examples/BundleRellich.lean) |
| I.8.32–35 | 閉像、補空間の評価、コンパクトな逆作用素、滑らかな切断での対称性から自己随伴性と直交分解。非負性の下でスペクトル下端を評価。Riemann 体積の存在と一意性を含む | [形式対称性](../Examples/EllipticFormalSymmetry.lean)・[分解](../Examples/EllipticDecomposition.lean)・[計量](../Examples/RiemannianDecomposition.lean) |
| I.8.36 | 主記号の強楕円性から Gårding の不等式。低階の係数に正値性を仮定しない | [Gårding](../Examples/GardingInequality.lean) |
| I.8.40 | 一般多様体上の分布切断。微分方程式の右辺が滑らかなら、解を表す滑らかな切断が一意に存在。非コンパクトでもよい | [分布解](../Examples/EllipticDistributions.lean) |
| I.8.60–61 | 任意次数で形式随伴を構成。Hodge ラプラシアンの主記号、強楕円性、積分によるエネルギー等式、コンパクト台をもつ調和形式の判定 | [主記号とエネルギー](../Examples/HodgeEnergy.lean) |
| I.8.63 | 完備 Riemann 多様体の L² 理論の (i)–(v)。カットオフ、個別および同時のグラフノルム近似、相互随伴性、弱いエネルギー等式 | [定義域](../Examples/HodgeDomains.lean)・[完備の場合](../Examples/CompleteHodge.lean) |
| I.8.65 | 共通の実スカラー主部をもつ二階の系について、空でない開集合上の一致から大域的一致を証明。低階で成分が混ざってよい。調和形式にも適用 | [局所原理](../Examples/SmoothContinuation.lean)・[調和形式](../Examples/HodgeContinuation.lean) |

I.8.22 では本文に現れる固有な埋め込みを扱います。任意の抽象的な境界付き多様体の二重化や延長定理は主張していません。I.8.60–61 ではコンパクト台のテストに対する積分の随伴性を使い、一意性を証明して余微分を指定しました。全次数の Hodge 星による表示はこの証明に必要ありません。I.8.63 の個別の定義域と相互随伴性には平坦性を使い、平行枠からその条件を導いています。I.8.65 の結論は開集合からの一意接続です。一点で無限位数の消滅を仮定する強一意接続は別の主張です。

## I.8.66 の証明済みの部分と残る仮定

[Greene–Wu 原論文](https://www.numdam.org/item/10.5802/aif.549.pdf) の p.231 の定理が ANNS の引用先です。一般の場合については、以下の三条件を明示した [ScalarEquation.embedding](../ANNS/ChapterI/GreeneCriterion.lean) が利用できます。実例の書き方は [GreeneWu.lean](../Examples/GreeneWu.lean) にあります。入力の座標方程式は滑らかな係数をもつ楕円型スカラー方程式で、結論は実数値の古典解ちょうど 2n+1 個による固有な滑らかな埋め込みです。

| 残る条件 | 原論文の箇所 | 証明での用途 |
|---|---|---|
| [LocalDirections](../ANNS/ChapterI/GreeneGerms.lean) | §1 の局所調和座標 | 各非零接ベクトルを検出する局所解の存在。[Runge.local_approx](../ANNS/ChapterI/GreeneLocalRunge.lean) に渡す |
| [Runge](../ANNS/ChapterI/GreeneGerms.lean) | §2, Lemma 2 | 補集合に相対コンパクトな成分がないコンパクト集合でのスカラー一様近似。二点の分離、小球での近似、各層での二定数の近似に使用 |
| [Colour](../ANNS/ChapterI/GreeneColour.lean) と被覆条件 | §3, Lemma 10 | 非分離なコンパクト集合を各色内で互いに素に並べ、n+1 色で覆う。原論文の三角形分割に由来するこの被覆の存在が未証明 |

さらに、一般の Riemann 計量の Laplace–Beltrami 作用素をこのスカラー座標方程式に具体化し、ANNS の次数 0 の作用素と照合する必要があります。これらを満たす大域的な証人は登録していません。三角形分割の存在も仮定として有効化していません。

一方、[弱解の正則性](../ANNS/ChapterI/GreeneWeyl.lean)と[解空間の閉性](../ANNS/ChapterI/GreeneKernel.lean)、[局所近似からの微分の分離](../ANNS/ChapterI/GreeneApproximation.lean)、[コンパクトな穴埋め](../ANNS/ChapterI/GreeneFilling.lean)、[増大列](../ANNS/ChapterI/GreeneExhaustion.lean)、[補正の収束](../ANNS/ChapterI/GreeneLimit.lean)と[固有性](../ANNS/ChapterI/GreeneProper.lean)を証明しました。射影には Hausdorff 次元と Baire の定理を使い、[有界な摂動での単射はめ込み](../ANNS/ChapterI/GreeneInjective.lean)を構成しました。任意有限個の点を除いた Euclidean 空間については [HarmonicGraph.harmonic_embedding](../ANNS/ChapterI/PuncturedHarmonicEmbedding.lean) が上の三条件なしで利用できます。

## 検証記録の読み方

[検証記録](VERIFICATION.md)と[仮定の台帳](external-inputs.json)を参照してください。追加の数学的公理はありません。I.8.66 の三つの引数は一般定理を証明済みと数えない理由です。公理監査に合格しても、定理の引数が幾何学的に実現されることまで保証するわけではありません。I.8.29・36 の [Kod]、I.8.40 の [Dy]、I.8.63 の [De4]、I.8.65 の [Ar]・[Sa] は本文の出典として記録し、証明への外部入力にはしていません。
