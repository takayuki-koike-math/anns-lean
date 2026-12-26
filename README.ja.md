# ANNS Lean

[English](README.md) · **[講義ページで検索](https://tkoike.com/lecture/komaba2026/?lang=ja#lean)** · [使用例](#使用例) · [収録状況](#収録状況) · [ビルドと利用](#ビルドと利用) · [検証記録](docs/VERIFICATION.md)

## このプロジェクトについて

ANNS Lean は、複素解析幾何・上田理論・1変数複素力学系の既知の結果を収めた Lean 4 ライブラリです。小池貴之の[講義ノート ANNS v1.2](https://tkoike.com/lecture/komaba2026/?lang=ja#notes) の番号や定理名から仮定と証明を調べ、ご自身のプロジェクトで利用できます。

[Stein 空間上の Cartan の定理 A・B](docs/OKA_CARTAN_SPACES.ja.md)や [Grauert の順像定理](ANNS/ChapterIII/ProperDirectImage.lean#L43)から、[正則写像の芽の線形化](docs/CHAPTER_III.ja.md#brjuno-yoccoz)、[複素曲面内の曲線に関する上田の定理](docs/UEDA.ja.md)まで検索できます。**第III章 §2 で収録した主要な結論に必要な[外部定理の入力](docs/ASSUMPTIONS.ja.md)は0件です。**

## 使用例

**Stein 空間上の高次コホモロジーの消滅（[Cartan の定理 B、III.2.165](https://tkoike.com/lecture/komaba2026/?lang=ja&anns=theorem_2_165_B#lean)）**

Stein 空間 $X$ 上の連接解析層 $\mathcal{F}$ について、すべての $q \ge 1$ で $H^q(X,\mathcal{F})=0$ となります。$X$ に特異点があっても使えます。

```lean
import ANNS.ChapterIII.OkaCartanSpaces

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165_B
```

[用例](Examples/OkaCartanSpaces.lean)では、`c` が複素空間の条件、`p` が Stein 性、`h` が層の連接性、`e` が $1 \le q$ の証明です。最後の一行で定理 B を適用します。

```lean
example (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  theorem_2_165_B c p h q e
```

[手元で試す](#ビルドと利用) · [定理の宣言](ANNS/ChapterIII/SteinSpaceNumbers.lean#L56) · [定理 A・B の使用例](Examples/OkaCartanSpaces.lean)

| 示したいこと | Lean での使い方 |
| --- | --- |
| 固有正則写像による連接層の順像・高次順像が連接であることを示す | [Grauert の順像定理、III.2.169](ANNS/ChapterIII/ProperDirectImage.lean#L43) |
| 複素曲面内の正の有限型の滑らかなコンパクト連結曲線について、その近傍から曲線を除いた領域に強多重劣調和関数が存在する | [上田の定理 V.4.6](Examples/UedaFiniteType.lean) |
| 無理数 $\theta$ に対し、二次式 $z \mapsto e^{2\pi i\theta}z + z^2$ が原点で線形化可能であるための必要十分条件を求める | [Brjuno–Yoccoz の判定 III.3.12](docs/CHAPTER_III.ja.md#brjuno-yoccoz) |
| 形式複素空間の第0段が Stein なら、連接加群の茎は大域切断で生成され、正の次数のコホモロジーは消滅する | [Cartan の定理 A・B、IV.2.16](docs/FORMAL_SPACES.ja.md#formal-modules) |
| 円板被覆を持つコンパクト連結 Riemann 面の正準束に正の計量を構成し、次数 $2g-2>0$ を得る | [III.2.177 の計算](docs/CHAPTER_III.ja.md#curve-metrics) |
| 種数 $g$ のコンパクト連結 Riemann 面で、非零の正則1形式から作る実ベクトル場の指数和 $2-2g$ を求める | [III.2.178 の指数公式](docs/CHAPTER_III.ja.md#curve-index) |
| 向きを保つ実解析的な円周微分同相写像と回転との実解析的共役を得る | [回転数が実二次無理数または Diophantine 条件を満たす場合、III.3.5–6](docs/CHAPTER_III.ja.md#circle-conjugacy) |
| 同じ回転数をもつ円周微分同相写像すべての解析的線形化を、回転に十分近い場合と近さを問わない場合とで判定する | [Brjuno 条件と Herman 条件、III.3.11](docs/CHAPTER_III.ja.md#herman-global) · [用例](Examples/HermanCriteria.lean) |
| 原点を固定し乗数の絶対値が 1 である正則な芽に対し、原点を含み、指定した許容領域の境界に接する不変な連結コンパクト集合を得る | [Pérez-Marco の定理、III.3.18](docs/CHAPTER_III.ja.md#siegel-compacta) · [用例](Examples/PerezContact.lean) |
| 回転角が無理数のとき、III.3.18 の証明で構成した各 $K$ の周期点と、境界で両側軌道が稠密な点の外部調和測度を求める | [III.3.27 と III.3.30](docs/CHAPTER_III.ja.md#siegel-compacta) · [用例](Examples/PerezBoundaryDynamics.lean) |
| 外部単葉写像の Laurent 係数と像の補集合の直径を評価する。 | [面積定理と III.3.22](ANNS/ChapterIII/PerezAreaTheorem.lean) |
| 複素空間を完備化するとき、中心の各点で元の局所環から完備化した構造層の茎への自然な写像が単射であることを示す | [IV.2.18 の茎の写像](docs/FORMAL_SPACES.ja.md#completion) · [用例](Examples/FormalSpaces.lean) |
| コンパクト Kähler 多様体上のユニタリ平坦直線束に値をとる正則な Čech 1 コサイクルに対し、多重調和な 0 コチェインで余境界方程式を解く | [V.4.7 と V.4.8 の法方向の有限ジェット](docs/FORMAL_SPACES.ja.md#primitives) · [用例](Examples/UedaPrimitives.lean) |

<details>
<summary>分野別の用例をもっと見る</summary>

| 分野 | Lean の用例 |
| --- | --- |
| 一変数関数論 | [Liouville の定理](Examples/OneSidedLiouville.lean) · [Lelong–Poincaré の公式](Examples/LelongPoincare.lean) |
| 形式冪級数 | [Siegel の優収束定理](Examples/Siegel.lean) |
| 層コホモロジー | [平坦係数の分解](Examples/FlatSheafResolutions.lean) · [コンパクト台付き積分](Examples/CompactIntegrationFormula.lean) |
| 多変数関数論 | [Hartogs の定理](Examples/SeparateAnalyticity.lean) · [岡の第一連接定理](Examples/FirstCoherence.lean) |
| Riemann 面 | [一意化と普遍被覆](Examples/Uniformization.lean) · [Riemann の写像定理](Examples/RiemannMapping.lean) |
| 外部等角写像 | [正規化外部写像の収束と無限遠を含む逆写像の収束](Examples/PerezNormalizedExterior.lean) · [単位円をまたぐ収束と回転数の連続性、III.3.23(ii)](docs/CHAPTER_III.ja.md#exterior-convergence) |
| 積分カレント | [閉性と一意性](Examples/RegularStokesTheorem.lean) · [Weil 因子](Examples/RegularWeilCurrent.lean) · [特異解析集合への制限](Examples/InducedRestriction.lean) · [特異点解消なしの応用](docs/CHAPTER_III.ja.md#integration-current) |
| 複素幾何 | [射影直線上の直線束](Examples/ProjectiveDegrees.lean) · [非特異平面曲線](Examples/SmoothPlaneCurves.lean) · [Serre 双対性](Examples/SerreDualityNoncompact.lean) |
| 三角形分割とホモロジー | [曲線](Examples/CurveTriangulations.lean) · [積と対角集合](Examples/CurveProducts.lean) · [滑らかな対](Examples/SmoothNeighborhoods.lean) · [局所可縮性と有限生成](Examples/ExampleCompactHomology.lean) |
| ブローアップ | [普遍性](Examples/UniversalBlowup.lean) · [滑らかな中心](Examples/SmoothCenterGeometry.lean) |
| 主化と特異点解消 | [座標単項式](Examples/MonomialSeparation.lean) · [有限段の解消](Examples/LocalBranchResolution.lean) · [局所有限な解消](Examples/ParallelResolution.lean) · [局所超曲面と勾配不等式](Examples/LocalHypersurfaces.lean) · [有限段階からの構成](Examples/ResolutionStages.lean) |
| 任意の被約複素空間に順序付きの局所有限な特異点解消が存在する | [III.2.72](ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean) · [自然数順の一つの塔を要求すると生じる反例](Examples/NaturalTowerCounterexample.lean) |
| III.2.72 | [特異集合がコンパクトな場合](Examples/SamuelCompactResolution.lean) · [コンパクト集合の近傍](Examples/CompactPartResolution.lean) · [局所的な分解](Examples/LocalResolutionFactors.lean) · [貼り合わせ](Examples/LocalResolutionSNC.lean) · [旧入力への反例](Examples/NaturalTowerCounterexample.lean) · [一つの塔と二つの塔](Examples/LocalResolutionSeries.lean) |
| [IV.2](docs/JET_LIMIT.ja.md) | [二変数の例](Examples/PlaneCompletion.lean) · [逆極限と茎](Examples/FiniteJetLimit.lean) |
| 芽と直線束 | [有限次近傍と形式単元](Examples/HolomorphicJets.lean) · [上田の可逆層](Examples/UedaComparison.lean) |
| 形式近傍 | [強 1 凸](Examples/FormalLine.lean) · [曲面](Examples/RossiPrinciple.lean) · [定義イデアルの変更](Examples/AdicInvariance.lean) · [次数0](Examples/GlobalSections.lean) · [次数1](Examples/PowerClasses.lean) |
| 直線束の形式原理 | [判定](Examples/EllipticLine.lean) · [核の例](Examples/EllipticLineWitness.lean) · [形式級数](Examples/JetSeries.lean) · [最良定数](Examples/FlatBounds.lean) |
| 正則写像の芽の共役 | [固定したジェットの延長障害 IV.8.11](docs/JETS_AND_AFFINE.ja.md#obstruction) · [共鳴と非共鳴の例](Examples/SchroederJets.lean) |
| 上田理論 | [線形化](Examples/UedaLinearization.lean) · [有限型と増大度](Examples/UedaFiniteType.lean) |
| アフィン直線束 | [小池・上田の定理 V.4.10](docs/JETS_AND_AFFINE.ja.md#affine) · [尽きる関数・定数性・Stein 性](Examples/Koike410Applications.lean) · [無限遠の因子のノルム](Examples/Koike410Scale.lean) |
| 楕円曲線の懸垂 | [ホロノミーと型](Examples/UedaSuspension.lean) · [周期軌道](Examples/UedaSmallCycles.lean) · [ジェットと計量](Examples/UedaJetMetric.lean) |
| [Oka ライブラリ](docs/OKA.ja.md) | [Cartan の定理 A・B](Examples/OkaCartan.lean) · [Grauert](Examples/OkaGrauert.lean) · [一般点での底変換](Examples/OkaGeneric.lean) · [超コホモロジー](Examples/OkaHyper.lean) |

</details>

## 収録状況

第I・II章では解析・幾何の基礎と層コホモロジーを扱い、第III章では多変数関数論、複素空間、Riemann 面、[局所力学系](docs/CHAPTER_III.ja.md#local-dynamics)に進みます。第IV・V章からは[形式複素空間](docs/FORMAL_SPACES.ja.md#formal-spaces)、[上田理論](docs/UEDA.ja.md)と[楕円曲線の懸垂](docs/SUSPENSION.ja.md)を中心に収録しています。

| ANNS v1.2 | Lean 検証済み | 仮定付き | 部分形式化 | 定義・記法 | 計 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [第I章](docs/CHAPTER_I_LOOKUP.md) | 230 | 0 | 0 | 13 | 243 |
| [第II章と章末問題](docs/CHAPTER_II_LOOKUP.md) | 107 | 0 | 0 | 27 | 134 |
| [第III章 §1](docs/CHAPTER_III.ja.md) | 41 | 0 | 0 | 4 | 45 |
| [第III章 §2](docs/CHAPTER_III.ja.md) | 168 | 0 | 0 | 39 | 207 |
| [第III章 §3 抜粋](docs/CHAPTER_III.ja.md#local-dynamics) | 25 | 0 | 1 | 3 | 29 |
| [第III章 章末問題 III.1–3](docs/CHAPTER_III.ja.md) | 3 | 0 | 0 | 0 | 3 |
| [第IV章 抜粋](docs/UEDA.ja.md) | 34 | 0 | 22 | 16 | 72 |
| [第V章 抜粋](docs/UEDA.ja.md) | 8 | 0 | 1 | 0 | 9 |
| **計** | **616** | **0** | **24** | **102** | **742** |

**Lean 検証済み** は記載の仮定のもとで Lean が形式証明を検査した項目です。III.1.37 は数学的内容を対象にしています。**仮定付き** は主要な結論に[外部定理](docs/ASSUMPTIONS.ja.md)の入力が必要な項目、**部分形式化** は原文の一部を扱う項目です。より強い形には追加の仮定が必要なことがあります。

第III章 §2 の全209項目のうち、168項目に Lean 検証済みの証明があり、39項目が定義・記法です。残る2項目は原典参照として表の集計から除いています。

幾何学的な仮定と構成の詳細は、[適合三角形分割](docs/CHAPTER_III.ja.md#triangulations)と[被約複素空間の局所有限な特異点解消](docs/RESOLUTION.ja.md)の解説を参照してください。

講義ノートで *Question*、*Problem*、*Conjecture* と記された12件は、今後も原典への案内だけを掲載します。これらについて研究上の先取権を主張しません。他の研究者による独立した研究や発表を制約する意図もありません。

第III章 §3 は30項目中29項目を収録しています。[番号別索引](docs/THEOREM_INDEX.md)から原典も参照できます。

Lean の検索対象は ANNS の742項目、[Riemann 面に関する補足](docs/RIEMANN.ja.md)1件、[Oka の主要な結果](docs/OKA_INDEX.md)23件の計766件です。講義ノートのみの135件と[式番号の索引](docs/CHAPTER_III_SUPPLEMENT.md)は別に集計します。たとえば `III.2.202` はトロイダル群、`III.2.(202)` は交点数の式です。

## 検索

[講義ページで検索](https://tkoike.com/lecture/komaba2026/?lang=ja#lean) · [オフライン検索用 HTML をダウンロード](https://github.com/takayuki-koike-math/anns-lean/raw/refs/tags/v0.89.0/docs/search.html) · [番号別索引](docs/THEOREM_INDEX.md)

[論文の Lean 補助資料を併用する用例](docs/PAPER_EXAMPLES.ja.md)では、特異曲線の定義関数、有限上田型と増大指数、平面三次曲線に沿う9点ブローアップを扱います。各用例の実行環境と仮定を個別に記載しています。本体の収録件数には含めていません。

[第I章](docs/CHAPTER_I_LOOKUP.md) · [第II章](docs/CHAPTER_II_LOOKUP.md) · [第III章](docs/CHAPTER_III_LOOKUP.md)

番号（`III.2.165`）、用語（`上田理論`）、宣言名（`theorem_2_165_B`）で検索できます。宣言を選ぶとソースへのリンクと `import`、`#check` の例が出ます。ダウンロード版はオフラインでも検索でき、**日本語** に切り替えられます。

たとえば `III.3.11` で円周上の解析的共役の必要十分条件、`Pérez-Marco` で不変コンパクト集合の存在を探せます。`周期点`、`稠密軌道`、`式 (266)` で、III.3.18 の構成で得られる集合上の力学系と外部回転数の比較を検索できます。

[Siegel の優収束定理 II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225)（本文207頁）は `Siegel` または `優収束` で見つかります。講義ノートのみの項目には PDF へのリンクがあります。講義ページは更新時期によって以前の版を表示することがあります。

複素空間が形式複素空間になる例は `IV.2.9`、正則関数の芽と形式級数の比較は `IV.2.20`、有限ジェット層の逆極限は `IV.2.21`、上田の可逆層は `IV.6.5`、直線束の形式原理は `IV.6.15` で探せます。懸垂の構成は `式 (309)`、有限型の存在・定数性定理は `V.4.6` です。

固定した共役ジェットを次の次数へ延長できるかを判定するには `IV.8.11`、正則アフィン直線束に関する小池・上田の定理には `V.4.10` を使います。

## ビルドと利用

以下の用例は [v0.89.0](https://github.com/takayuki-koike-math/anns-lean/releases/tag/v0.89.0) で利用できます。お使いの Lake プロジェクトで [Lean のバージョン](lean-toolchain)を合わせ、`lakefile.toml` に次の依存関係を追加します。

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "v0.89.0"
```

更新後は `lake-manifest.json` を保存すると、使用したコミットを固定できます。冒頭の[定理 B の例](#使用例)を試すには、プロジェクトで次のコマンドを実行し、新しい Lean ファイルに最初のコードブロックを貼り付けてください。証明まで試すには、[用例ファイル](Examples/OkaCartanSpaces.lean)を先頭から使ってください。

```sh
lake update anns
lake build ANNS.ChapterIII.OkaCartanSpaces
```

ほかの定理を使うには、[検索](#検索)で調べたモジュール名を `lake build` に指定してください。以下を開くと、主な定理の `import` と `#check` の例を確認できます。

<details>
<summary>上田理論・形式近傍・懸垂</summary>

[一点を中心とするモデルの射と正則写像の芽](docs/FORMAL_SPACES.ja.md#pointed-germs)の対応は IV.1.13、[被約中心をとる関手の左随伴](docs/FORMAL_SPACES.ja.md#center-adjunction)は IV.1.14 で扱います。

[形式複素空間の基礎](docs/FORMAL_SPACES.ja.md#formal-spaces)では、構造層の連接性と局所環のネーター性、有限段のデータからの連接加群の復元を扱います。[IV.2.16](docs/FORMAL_SPACES.ja.md#formal-modules) は第0段が Stein のときの大域生成と高次コホモロジーの消滅を与えます。[IV.2.18–19](docs/FORMAL_SPACES.ja.md#completion) では連接イデアルに沿う完備化と連接加群の完備化の完全性を扱います。

各有限段で正則な単元に持ち上がっても、全段を実現する正則関数の芽があるとは限りません。[IV.2.22 と IV.6.4 の階乗級数](docs/ADIC_GERMS.ja.md)がその例です。[IV.6.5](Examples/UedaComparison.lean) では中心への制限がユニタリ平坦な直線束から上田の可逆層を作ります。

無限型の場合は、法束が所定の条件を満たせば [IV.8.13](Examples/UedaLinearization.lean) で線形化できます。正の有限型 $m$ では [V.4.6](Examples/UedaFiniteType.lean) が、各 $a>m$ に対して増大度 $r^{-a}$ の強多重劣調和関数の存在と、ある $0<b<m$ で増大度が $o(r^{-b})$ となる多重劣調和関数の定数性を与えます。[楕円曲線の懸垂](docs/SUSPENSION.ja.md)では帰還写像から型を調べられます。

被約中心がコンパクトなら、[IV.2.28](docs/FORMAL_SPACES.ja.md#formal-cohomology) で完備化のコホモロジーを有限ジェットのコホモロジー群の射影極限として計算し、[IV.2.29](docs/FORMAL_SPACES.ja.md#formal-kernel) で完備化への制限の核を各段の核の共通部分として求められます。 可逆層の類を完備化に送る写像は [IV.6.9](docs/FORMAL_SPACES.ja.md#picard-completion) にあります。

指定したジェットを一段延長したいときは、曲面内の滑らかなコンパクト曲線の定義関数系には [IV.8.1](docs/JETS_AND_AFFINE.ja.md#defining-functions) の上田類を、斉次補正が可能な図式の比較には [IV.8.8](docs/JETS_AND_AFFINE.ja.md#comparison-jet-lifting) を使えます。 [IV.8.11](docs/JETS_AND_AFFINE.ja.md#obstruction) では Schröder 方程式で固定した共役ジェットの延長障害を計算します。全次数で非共鳴なら形式共役が得られます。収束には別の議論が必要です。

[小池・上田の定理 V.4.10](docs/JETS_AND_AFFINE.ja.md#affine) は、コンパクト連結 Kähler 多様体上の正則アフィン直線束で、線形部の第一 Chern 類が捩れで正則切断がない場合を扱います。底が曲線なら全空間は滑らかな強多重劣調和な尽きる関数をもち、Stein です。底の複素次元が 2 以上なら全空間上の強多重劣調和関数は存在しません。 [コンパクト化と無限遠でのノルムの構成](ANNSUedaBridge/Koike410PCompactified.lean)にも同じ仮定を使えます。

上田理論には `lake build ANNS.Ueda` を使います。[別パッケージの追加は不要です](docs/UEDA_SOURCES.md)。

```lean
import ANNS.Ueda

#check ANNS.ChapterIV.JetTopology.Cylinder.Plane.remark_2_20
#check ANNS.ChapterIV.JetTopology.Cylinder.Plane.all_finite_not_joint
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.completionIso
#check ANNS.ChapterIV.JetTopology.AnalyticLine.example_2_24
#check ANNS.ChapterIV.JetTopology.ComparisonLine.definition_6_5
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.theorem_6_15
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.proposition_2_23
#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.corollary_6_14
#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.surface_formal_principle
#check ANNS.ChapterIV.SmoothCurve.theorem_8_13
#check ANNS.ChapterIV.Suspension.suspension_309
#check ANNS.ChapterIV.Suspension.Data.remark_4_7_4_fixed
#check ANNS.ChapterV.theorem_4_6
#check ANNS.ChapterV.theorem_4_6_normalized
#check ANNS.ChapterV.theorem_4_6_little_o
#check ANNS.ChapterIV.Conjugacy.proposition_8_11
#check ANNS.ChapterIV.Conjugacy.proposition_8_11_germ
#check ANNS.ChapterV.Affine.theorem_4_10
#check ANNS.ChapterV.Affine.theorem_4_10_divisor
```

</details>

<details>
<summary>円周上の解析的共役と回転数の条件　III.3.11</summary>

向きを保つ実解析的な円周微分同相写像を考え、回転数を一つの無理数に固定します。正の半幅をもつ帯を指定し、帯上で回転に十分近い写像が**すべて**回転に解析的に共役となるための必要十分条件が Brjuno 条件です。近さの制約を外し、**すべての写像**に対して共役を得るための必要十分条件が Herman 条件です。[正確な定式化](docs/CHAPTER_III.ja.md#herman-global)

```lean
import ANNSUedaBridge.HermanOptimal

#check ANNS.ChapterIII.Dynamics.remark_3_11_local_iff
#check ANNS.ChapterIII.Dynamics.remark_3_11_global_class
#check ANNS.ChapterIII.Dynamics.remark_3_11_optimal
```

</details>

<details>
<summary>三角形分割・強変形収縮・ホモロジー</summary>

**コンパクトな解析的集合のホモロジー（[III.2.56](https://tkoike.com/lecture/komaba2026/?lang=ja&anns=compact_homology_2_56#lean)）**　複素空間のコンパクトな解析的部分集合 $A$ について、どの次数 $q$ でも $H_q(A, \mathbb{Z})$ は有限生成です。周囲の複素空間に特異点があっても使えます。最後の一行で定理に渡すのは、空間と集合に関する3つの仮定と次数 $q$ だけです。

```lean
import ANNS.ChapterIII.CompactHomologyGeneral

noncomputable section

open Set
open ANNS.ChapterII.Ringed ANNS.ChapterIII ANNS.AlgebraicTopology
open ComplexGeometry ComplexGeometry.AnalyticGeometry

variable {R : LocRingSpC} {A : Set R.space}

example (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hc : IsCompact A) (q : ℕ) : Module.Finite ℤ (IntegralSingularHomology A q) :=
  compact_homology_2_56 h ha hc q
```

[用例の全文](Examples/ExampleCompactHomology.lean) · [証明を読む](ANNS/ChapterIII/CompactHomologyGeneral.lean)

**III.2.55–56**　純次元複素多様体の解析的部分集合 A と A 上の解析的部分集合 C に対して、[`theorem_2_55_global`](ANNS/ChapterIII/WeierstrassComplexGlobal.lean) が A と C をともに部分複体とする周囲の三角形分割を与えます。[`analytic_pair_global`](ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean) では C に強変形収縮する **A 内での C の開近傍** を任意に小さく取れます。A がコンパクトなら `compact_homology_global` が全次数で整係数特異ホモロジーの有限生成を与えます。後者には周囲が任意の複素空間でも成り立つ[別証明](Examples/ExampleCompactHomology.lean)があります。

従来の `theorem_2_55`、`analytic_pair`、`compact_homology` には、第1引数として [`real_triangulation`](ANNS/ChapterIII/WeierstrassGlobal.lean) を渡せます。閉複素部分空間・曲線・配置空間については[第III章の案内](docs/CHAPTER_III.ja.md#triangulations)を参照してください。

`lake build ANNS.ChapterIII.AnalyticNeighborhoodGlobal`

```lean
import ANNS.ChapterIII.AnalyticNeighborhoodGlobal

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

#check real_triangulation
#check theorem_2_55_global
#check analytic_pair_global
#check compact_homology_global
```

必要な部分だけをビルドすることもできます。例えば[コンパクト Riemann 面の有限三角形分割](docs/RIEMANN.ja.md)には `lake build ANNS.Riemann.Triangulation` を使います。

```lean
import ANNS.Riemann.Triangulation

#check ANNS.Riemann.compact_riemann_triangulable
```

</details>

<details>
<summary>主化と特異点解消</summary>

**III.2.71 と式 (168)**　複素多様体のどの連結成分でも恒等的に零でない連接イデアルに対し、`Marked.theorem_2_71` が任意のコンパクト集合の近傍で対数解消を与えます。式 (168) の有効因子には重複度も含まれます。従来の補題の引数 `PrincipalizationInput` には `Marked.principalization_input` を渡せます。

**III.2.72**　任意の被約複素空間に `ANNS.ChapterIII.SyncOrderedResolutionTheorem` の `Marked.Synchronization.theorem_2_72_ordered` を使えます。一つの固有改変が正則部分上で同型となり、各相対コンパクト開集合上で滑らかな閉中心の有限回のブローアップに分解されます。特異集合がコンパクトなら、同じ射が空間全体で有限分解をもちます。

特異集合の各連結成分がコンパクトなら `IdentityGluing.Neighbourhoods.resolve_compact_components` により、自然数順の一つの塔も選べます。ほかの形も含めて[必要な条件と旧版からの移行](docs/RESOLUTION.ja.md)を参照してください。

主化や特異点解消を使う場合は、次のモジュール名を `lake build` に指定してください。

```lean
import ANNS.ChapterIII.MarkedPrincipalizationInput
import ANNS.ChapterIII.TowerMixedComponents
import ANNS.ChapterIII.StableStrategy
import ANNS.ChapterIII.SamuelCompactResolution
import ANNS.ChapterIII.NaturalTowerCounterexample
import ANNS.ChapterIII.CompactPartResolution
import ANNS.ChapterIII.LocalResolutionSNC
import ANNS.ChapterIII.LocalResolutionSeries

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.theorem_2_71
#check Marked.principalization_input
#check Marked.Samuel.compact_singular_resolution
#check Marked.CompactPart.finite_near
#check LocalBlowups.Compatible.log_singular
#check IdentityGluing.Neighbourhoods.resolve_compact_components
#check LocalBlowups.two_not_one
#check NaturalTower.Sheets.not_desingularizationInput
#check IdentityGluing.Neighbourhoods.mixed_components
#check Stationary.resolved_iff_settles
```

</details>

<details>
<summary>手元のリポジトリで宣言を探す</summary>

このリポジトリを手元に取得した場合は、Python 3.11 以降でビルド前に必要な `import` を調べられます。

```sh
python3 scripts/lookup.py IV.6.15 --lean --match Bundle.theorem_6_15
python3 scripts/lookup.py IV.6.14 --lean --match corollary_6_14
python3 scripts/lookup.py IV.8.13 --lean --limit 1
python3 scripts/lookup.py V.4.6 --lean --limit 3
python3 scripts/lookup.py IV.7.4 --lean --limit 1
python3 scripts/lookup.py III.2.71 --lean --match Marked.theorem_2_71
python3 scripts/lookup.py III.2.72 --lean --match theorem_2_72_ordered
python3 scripts/lookup.py III.2.72 --lean --match compact_singular_resolution
python3 scripts/lookup.py III.2.72 --lean --match CompactPart.finite_near
python3 scripts/lookup.py III.2.72 --lean --match Compatible.log_singular
python3 scripts/lookup.py III.2.72 --lean --match not_desingularizationInput
python3 scripts/lookup.py IV.2.24 --lean --match example_2_24
python3 scripts/lookup.py IV.6.5 --lean --match definition_6_5
```

</details>

## 検証と著者について

小池貴之の数学的な指示のもとで OpenAI Codex が Lean コードを生成しました。多くの場合、講義ノート自体が証明方針の指示になりました。小池はまだ独力で Lean コードを読めず、Codex の説明を通じて内容を把握しています。形式化した命題と原文との数学的な対応は別途ご確認ください。

ライブラリ全体のビルド、用例の検査、公理の確認には Git と Elan を用意し、リポジトリ直下で次を実行してください。[検証記録](docs/VERIFICATION.md)

```sh
lake exe cache get
python3 scripts/verify.py
```

[今後の課題](docs/ROADMAP.md)も参照してください。原文との相違にお気づきの場合は、ノートの番号と Lean 宣言の完全名を添えてお知らせください。

## 旧版からの移行

公開履歴の整理に伴い、v0.61.0 から v0.80.0 までのリリースとタグは取り下げました。これらを参照していた場合は、新しい作業場所で v0.89.0 を指定し、利用する宣言と仮定を確認してください。

**[III.2.72 の旧入力をお使いの方へ](docs/RESOLUTION.ja.md#以前の利用箇所の移行)**　すべての被約複素空間で自然数順の塔が一つ取れると仮定した旧入力 `DesingularizationInput` には反例があります。原文442頁の局所有限性に対応する `theorem_2_72_ordered` に移行してください。

**積分カレント**　III.2.100 の直接証明は `Source.Direct.remark_2_100` です。[誘導体積を使う条件と旧版との比較](docs/INDUCED_RESTRICTION.ja.md)を参照してください。`Integration.IsIntegral.formula` の変更点は[第III章の案内](docs/CHAPTER_III.ja.md#integration-current)にあります。

## 引用とライセンス

Takayuki Koike, *ANNS Lean*, 0.89.0 (2026). 引用時にはコミットIDと宣言の完全修飾名を、番号付きの項目には ANNS v1.2 の番号も併記してください。[引用情報](CITATION.cff)

Copyright © 2026 Takayuki Koike. ソフトウェアには [Apache License 2.0](LICENSE) を適用します。[第三者の著作物に関する表示](docs/THIRD_PARTY_NOTICES.md)もご覧ください。講義ノートや参考文献の PDF は適用対象外です。
