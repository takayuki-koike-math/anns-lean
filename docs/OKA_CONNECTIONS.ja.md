# 第III章後半の Oka 接続と固定入力

## 公開版での利用

`import ANNS.ChapterIII` で、番号別の宣言とその依存先を読み込めます。このリポジトリには [Oka 0.1135.0](OKA.ja.md) の全4,276モジュールが入っています。分冊や追加の ZIP は不要です。第III章はこのうち 152 本を直接 import し、依存先を含めて 2,810 本を使います。

第III章の検証時には、第I・II章の ANNS v0.52.0、Oka 0.64.0 と Oka 0.1135.0 を使いました。旧版の `Oka/` 以下の全1,660本は両版で一致します。新しい版のみに含まれる [追加の 1,381 本](oka-extension.json) と合わせ、[利用したファイルと出典](CHAPTER_III_SOURCES.json)を確認できます。公開版では [Oka の集約ファイル](../Oka.lean) も 0.1135.0 のものです。

## 本文の番号と入口

| 番号 | 入口 | 主な内容 |
| --- | --- | --- |
| 122・166・173–174 | [CoherentTopology](COHERENT_TOPOLOGY.ja.md) | 切断の位相、縮小、有限 Leray 被覆 |
| 155–157・165 | [SteinVanishing](STEIN_VANISHING.ja.md) | 強 1 完備性からの消滅、一般複素空間の Stein 判定 |
| 158–160・175 | [StrongBoundaries](STRONG_BOUNDARIES.ja.md) | 境界拡大と有限性 |
| 162 | [LeviEquivalences](LEVI_EQUIVALENCES.ja.md) | 領域の各条件からの岡–Cartan の定理 |
| 167–172 | [NormalizationAndImages](NORMALIZATION_AND_IMAGES.ja.md) | 第三連接性、正規化、Stein 分解、固有像、Chow |
| 181–188 | [ExceptionalSets](EXCEPTIONAL_SETS.ja.md) と [ConvexSpaces](CONVEX_SPACES.ja.md) | 正則凸性、例外集合と Rossi の単射性 |
| 198–203 | [KazamaComparison](KAZAMA_COMPARISON.ja.md) | 商多様体の層コホモロジー、回転差分、コサイクル |
| 203 | [PuncturedFlatness](PUNCTURED_FLATNESS.ja.md) | 大域 ∂∂̄ 補題、実第一 Chern 類、平坦性 |
| 204 | [UedaEstimate](UEDA_ESTIMATE.ja.md) | 平坦な切断の評価と商距離 |
| 205 | [FlatFiberFunctions](FLAT_FIBER_FUNCTIONS.ja.md) | 四領域の正則関数、Picard 群での位数と冪写像 |
| 206 | [係数類と消滅判定](FLAT_FIBER_VANISHING.ja.md) | 第85〜90分冊。共通の局所枠、下極限、係数類から四つの領域での消滅判定まで。 |
| 206–208 | [平坦直線束の臨界半径と非分離性](FLAT_FIBER_LIMITS.ja.md) | 第91〜97分冊。座標被覆の Leray 性、自然位相、余境界の極限、制限と消滅半径。 |
| 209 | [有限位数の係数と基底の H¹](FLAT_FIBER_PERIODS.ja.md) | 第98〜102分冊。式 (241)、周期係数による判定、引き戻し、積、定数項による分裂。 |
| 209 | [引き戻しと積の同型](FLAT_FIBER_TENSOR.ja.md) | 第103〜105分冊。式 (246)、双方向の制限、分離性・次元の分類。 |
| 191 | [Nemirovski の定理](NEMIROVSKI.ja.md) | 第106〜109分冊。Levi 平坦境界、レベル帯の積分と接触点の評価。 |
| 195 | [大沢の補題](OHSAWA_ESTIMATE.ja.md) | 第110分冊。台上の下界による推定と式 (229)・(230)。 |
| 194 | [大沢の Runge 型近似](OHSAWA_RUNGE.ja.md) | 第111–119分冊。台上での曲率正値性、標準切断の乗算による直極限とコンパクト集合上一様近似。 |
| 192–193 | [大沢の境界評価と演習](OHSAWA_HARTOGS_ESTIMATES.ja.md) | 第120–130分冊。完備計量・曲率摂動・最高次数の解・台付き消滅からの延長。台の回収は次の行を参照。 |
| 192 | [大沢の Hartogs 型延長定理](OHSAWA_HARTOGS_THEOREM.ja.md) | 第131・137・138分冊。第137分冊は旧第132–136分冊の併合版。最小作用素で解き、零延長と恒等定理で台を回収することで消滅、一意延長、境界連結性を証明。 |
| 196 | [大沢の因子補集合と Lefschetz 同型](OHSAWA_LEFSCHETZ.ja.md) | 第139–144分冊。排出関数、台付きの正則形式、位相と有限性、最高次数の消滅と外積写像。 |
| 132 | [強双対と開写像性](SERRE_DUAL_TOPOLOGY.ja.md) | 第145–150分冊。通常側の Schwartz 性、両方向の連続性と全射時の開写像性。残る比較と端点は別扱い。 |
| 132 | [Serre 双対性の一般形](SERRE_DUALITY_NONCOMPACT.ja.md) | 第151–159分冊。通常・台付きカレントとの比較、積分による二つの連続全射と六条件の同値、最上次数を含む。 |
| 132 | [選択独立性と第二可算な場合](SERRE_DUALITY_NONCOMPACT.ja.md) | 第160分冊。計量、被覆、コンパクト排出によらないことと第二可算な多様体での入口。 |
| 113・135 | [特異計量の正則化](METRIC_SMOOTH_APPROXIMATION.ja.md) | 第161–165分冊。大域増大近似と曲率誤差の構成、式 (187)、Nadel 消滅。 |
| 103 | [Siu の解析性と分解](SIU_ANALYTICITY.ja.md) | 第166–170分冊。全正次元で上位集合の解析性・一般係数、次元 2 以下で式 (175) を追加仮定なしに証明。 |
| 57・(164) | [Łojasiewicz の勾配不等式](GRADIENT_WITHOUT_RESOLUTION.ja.md) | 第171・172分冊。任意次元の実解析関数で主化・解消の入力を除いた。 |
| 88 | [Fornæss–Narasimhan の円板判定](FORNAESS_NARASIMHAN.ja.md) | 第173～179分冊の40本。局所射影と比較原理、連続多重劣調和補間、特異点での局所延長、非被約を含む円板判定 |
| 96・(172) | [正則部分上の積分](REGULAR_INTEGRATION.ja.md) | 第180–186分冊。局所射影、体積評価、分割に依存しない絶対収束、カレントの連続性、双次数、半正値性、測度係数。 |
| 96 | [特異集合を横切る Stokes](REGULAR_STOKES_THEOREM.ja.md) | 第187–192分冊。式 (172) の閉性を特異点解消なしに示し、積分カレントの存在と一意性を任意次元で証明。 |
| 96・98・99・103 | [一般の因子と切片](REGULAR_WEIL_CURRENT.ja.md) | 第193–196分冊。固有な源との比較、正則部分の切片公式と例外集合、任意次元の因子積分と一意性。 |
| 96・98・99・103・139・(204) | [正則部分による直接構成](DIRECT_CURRENT_COMPARISON.ja.md) | 第197・198分冊。一般の解消への依存を外し、固有モデルでの計算は比較補題に移した。 |
| 71・72 | [局所解消の大域化](LOCAL_RESOLUTION_DESCENT.ja.md) | 第205–220分冊。局所主化と解消塔を台の外へ延長し、孤立した点の主化を扱う。 |
| 71・(168) | [曲面での対数解消](SURFACE_RESOLUTION.ja.md) | 第221–234分冊。曲面上の主化から例外集合を含む単純正規交叉まで。 |
| 72 | [正規化の点ブローアップへの分解](CURVE_RESOLUTION_TOWER.ja.md) | 第235–242分冊。局所次元1以下の被約空間で、特異点が無限個の場合を含む。 |
| 71・72 | [普遍ブローアップ](UNIVERSAL_BLOWUP.ja.md) | 第243–245分冊。被約複素空間上で局所有限生成イデアルが稠密な開集合上で単位イデアルなら、普遍性をもつ固有改変を構成する。 |
| 71・72・(168) | [滑らかな中心のブローアップ](SMOOTH_CENTER_GEOMETRY.ja.md) | 第246–249分冊。任意次元で、台が滑らかで重複度が局所条件を満たす場合の一段主化と有効 Cartier 因子を構成する。 |
| 71・(168) | [単項式イデアルの主化](MONOMIAL_PRINCIPALIZATION.ja.md) | 第250–253分冊。有限個の標識をもつ単純正規交差の族に沿って全点で共通の有限な単項式表示があるとき、任意次元で大域的な対数解消を構成する。 |
| 71・72 | [単項式イデアルと枝の分離](MONOMIAL_SEPARATION.ja.md)・[集合の近傍での解消](NEIGHBORHOOD_RESOLUTION.ja.md) | 第254–257分冊。共通の座標系で与えた単項式族の主化と、正規交差の枝の分離を扱う。 |
| 72 | [局所的な枝数による解消](LOCAL_BRANCH_RESOLUTION.ja.md) | 第258–261分冊。枝の大域標識は不要で、枝数または次元の上界から有限段の解消を得る。 |
| 72 | [局所有限な解消](PARALLEL_RESOLUTION.ja.md) | 第262–266分冊。特異点だけに局所正規交差超曲面表示を仮定して、次元や枝数の一様上界を使わずに解消する。 |
| 71 | [制御変換](MARKED_TRANSFORM.ja.md) | 第267–270分冊。微分イデアルを用いて滑らかな閉中心の許容性を判定する。 |
| 71 | [局所最大接触超曲面](MARKED_CONTACT_THEOREM.ja.md) | 第271–274分冊。Giraud の補題と許容列に沿う最大接触条件の保存を扱う。 |

## 分冊からの受け入れ

[対応表](oka-connections.json) に第198分冊までの受け渡しのうち統合した 1100 本を収めました。`inputs` は受け渡しごとの SHA256SUMS のハッシュです。`ANNS` のキーは本体内のファイル名から拡張子を除いたものです。`batch` と `path` が受領元、`original` と `local` が変更前後の SHA-256 です。元の分冊をビルド時に読み込む必要はありません。 第205–274分冊については上表の各解説から利用例と検査箇所を確認できます。

* III.2.104 の `SectionSystem` と名前が重なる III.2.166 のファイルは `CoherentSectionSystem` とし、`CoherentSectionTopology` と `WeakSectionEvaluation` から import します。Lean 内の宣言名は保持します。
* `StrongExhaustion`、`CompactQComplete`、`OpenManifoldComplete`、`GrauertWeakComplete` は先に本体で利用した共通部分を各 `Core` から読み込みます。境界距離の議論でも `BoundaryHullCore`、`DistanceContact` などの共通部分を再利用します。
* ANNS 本体の `SteinDolbeault` と `CompleteDolbeault` で III.2.155 の形式・カレントによる結論を III.2.116・165 と接続します。
* 用例は分冊の利用例を各入口ごとにまとめ、III.2.155 には形式の解を取り出す例まで加えました。公理と宣言依存は `Verification/`、番号と宣言の照合は [Catalog](../Verification/Catalog.lean) にあります。

* 第198分冊で差し替えた21本には、以前の本体由来の19本と、分冊から受領済みの2本（RegularCurrentType、RegularIntegralComparison）を含みます。[変更履歴](regular-integration-revisions.json) に旧版・新版のハッシュと旧分冊の対応を保存しました。
