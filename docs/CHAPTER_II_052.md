# Chapter II　定理番号から Lean の証明を探す

ANNS v1.2 の Chapter II §2・§3 と章末問題を対象にした v0.52.0 の案内です。[番号別早見表](CHAPTER_II_LOOKUP.md)の 127 項目のうち、100 項目は「Lean検証済み」、27 項目は定義・記号です。mini-exercise 8 問と章末問題 3 問をこの件数に含めています。§1 の Siegel に関する 7 項目は別プロジェクトで、本パッケージの検証対象から外れます。

「Lean検証済み」は、明記された仮定のもとで形式化した命題の証明を Lean が検査したことを示します。原文との対応は別途確認が必要です。

[解答対応表](#exercises)　[利用例](#examples)　[仮定と出典](#inputs)　[検証記録](VERIFICATION.md)

## 引用の手順

リポジトリのルートで次のコマンドを実行できます。検索には Python の標準ライブラリのみを使います。

```sh
python3 scripts/lookup.py II.3.65 --lean --limit 3
python3 scripts/lookup.py II.3.73 --lean --match formula73_representative
python3 scripts/lookup.py II.3.79 --lean --match theorem_3_79
python3 scripts/lookup.py "Mini-Exercise II.3.88" --lean --limit 2
python3 scripts/lookup.py II.Ex.2 --lean --match contour
```

`--lean` は必要な import と `#check` を出力します。`--limit` で出力数を指定できます。`--match` は全登録宣言の名前とモジュール名を大文字小文字を区別せずに検索し、末尾の名前が一致したものを先に表示します。補題を含めてすべて見るには `--lean --all`、本文のページや対応範囲などを取り出すには `--json` が使えます。

次の例はコンパクト台の比較を代表元上で計算する定理です。Lean で型を表示した後、証明では `#check` の後ろの名前を使います。

```lean
import ANNS.ChapterII.LocalDRIntegrationClass

#check ANNS.ChapterII.LocalDeRham.Supported.formula73_representative
```

## II.3.65 と II.3.73 の使い分け

本文の式 (85) は通常のコホモロジー、II.3.73 はコンパクト台付きです。工夫が必要なのは非コンパクトな場合です。台を忘れる写像も比較できます。

| 目的 | 通常 | コンパクト台 |
| --- | --- | --- |
| 形式と層コホモロジーを比較 | [`example_3_65_forms`](../ANNS/ChapterII/LocalDRDeRham.lean#L31) | [`example_3_73_forms`](../ANNS/ChapterII/LocalDRDeRham.lean#L66) |
| カレントと層コホモロジーを比較 | [`example_3_65_currents`](../ANNS/ChapterII/LocalDRTopCurrents.lean#L73) | [`example_3_73_currents`](../ANNS/ChapterII/LocalDRCompactCurrents.lean#L60) |
| 形式とカレントを直接比較 | [`formula85`](../ANNS/ChapterII/LocalDRFormula85.lean#L33) | [`formula73`](../ANNS/ChapterII/LocalDRFormula73.lean#L32) |
| 積分写像を確認 | [`formula85_apply`](../ANNS/ChapterII/LocalDRFormula85.lean#L51) | [`Supported.formula73_representative`](../ANNS/ChapterII/LocalDRIntegrationClass.lean#L45) |
| 平坦な大域枠を持つ直線束 | [`Gauge.formula86`](../ANNS/ChapterII/FrameGaugeFormula.lean#L49) | [`Gauge.formula73_scalar`](../ANNS/ChapterII/FrameGaugeFormula.lean#L86) |
| コンパクト集合の増大列を変更 | [`changeExhaustion_formula85`](../ANNS/ChapterII/LocalDRExhaustion.lean#L83) | [`Supported.formula73_independent`](../ANNS/ChapterII/LocalDRIntegrationIndependent.lean#L37) |

### 分解と係数

* [`flatSheaf`](../ANNS/ChapterII/LocalDRFlat.lean#L77) は平坦切断の層です。[`forms_resolution`](../ANNS/ChapterII/LocalDRFlat.lean#L79) と [`currents_resolution`](../ANNS/ChapterII/LocalDRCurrentResolution.lean#L83) はそれぞれ微分形式とカレントの層の分解を構成します。II.3.66 の区別に従い、分解の射には局所定数の係数を使い、各項の細層性には滑らかな関数による乗法を使います。
* 平坦係数には Chapter I の局所定数な遷移関数と実際のファイバーを使います。微分形式側の分解には向きを使いません。カレントとの積分比較には、実座標、向き付けたアトラスとコンパクト集合の増大列を渡します。式 (86) のスカラー係数との同一視には指定した平坦な大域枠を使います。
* [`OpenCurrents.functional_support`](../ANNS/ChapterII/LocalDRJetSupport.lean#L80) は滑らかな試験形式全体に作用する連続汎関数の台を制御します。[`Supported.current_apply`](../ANNS/ChapterII/LocalDREvaluate.lean#L53) はコンパクト台を持つ形式について、試験形式自体の台にはコンパクト性を課さず積分を計算します。[`forgetCurrents_eq_map`](../ANNS/ChapterII/LocalDRForgetGeometric.lean#L65) は台を忘れる導来写像をコンパクト台付き試験形式への制限と同定します。
* [`Vector.ordinaryForms`](../ANNS/ChapterII/LocalDRVectorForms.lean#L31) では複素ベクトル空間の層を使います。[`abelianEquivalence`](../ANNS/ChapterII/ConstantModulesAbelian.lean#L47) で整数係数の加群の層とアーベル群の層を行き来できます。係数を部分環に制限する場合の台付き比較は [`SubringCoeffs.formula_73`](../ANNS/ChapterII/LocalScalarsCurrents.lean#L52) にあります。
* II.3.67・71・72・74 では開部分空間の層、台の拡大、制限、零延長を扱います。[`OpenFlat.integration_endBoundary`](../ANNS/ChapterII/InfinityIntegration.lean#L66) は無限遠の芽から台付きコホモロジーへの接続射と積分の整合性を与えます。

### 写像に沿った比較

* [`Change.in_chart`](../ANNS/ChapterII/FlatTransportEvaluation.lean#L33) は局所枠を取り替えたときの微分形式の変換則を示します。平坦な同一視を伴う滑らかな写像では [`Pull.inverseImage`](../ANNS/ChapterII/SmoothPullInverse.lean#L85) が平坦切断の層の逆像を同定し、[`Pull.ordinary`](../ANNS/ChapterII/SmoothPullOrdinary.lean#L60) と [`Pull.global_cech`](../ANNS/ChapterII/SmoothPullCech.lean#L39) が微分形式・層・Čech の各引き戻しを比較します。可縮開集合の逆像が可縮なら [`Pull.ordinary_bijective`](../ANNS/ChapterII/SmoothPullEquivalences.lean#L42) と [`Pull.cech_bijective`](../ANNS/ChapterII/SmoothPullEquivalences.lean#L61) を使えます。
* 係数の階数が異なるときも [`LinearPull.homLinearEquiv`](../ANNS/ChapterII/ParallelLinearAdditive.lean#L69) を使うと、複素局所系の射と平坦な枠で局所定数な長方形の行列との対応が得られます。[`LinearPull.inverseEquiv`](../ANNS/ChapterII/ParallelLinearEquivalence.lean#L65) は逆像層からの射で書いた形です。底写像の連続性だけでこの対応を構成し、滑らかな場合には [`LinearPull.globalForms_recover`](../ANNS/ChapterII/ParallelLinearNaturality.lean#L62) で微分形式への作用を計算します。[`LinearPull.cech_recover`](../ANNS/ChapterII/ParallelLinearNaturality.lean#L49) と [`LinearPull.compact_recover`](../ANNS/ChapterII/ParallelLinearNaturality.lean#L54) は Čech と台付きの場合の比較です。
* コンパクト台の引き戻しには固有写像を使います。[`Pull.compact_proper`](../ANNS/ChapterII/SmoothPullForget.lean#L50) で台付きコホモロジーとの一致、[`Pull.forget`](../ANNS/ChapterII/SmoothPullForget.lean#L44) で台を忘れる写像との可換性を参照できます。一般の台の族では [`pull_discard`](../ANNS/ChapterII/SupportPullExt.lean#L59) が使えます。

### カレントへの作用

同じ多様体上で係数束を取り替える場合には、[`LinearPull.dualForms_pair`](../ANNS/ChapterII/ParallelDualPair.lean#L62) が双対係数の試験形式との点ごとのペアリングを計算します。[`LinearPull.localCurrentMap`](../ANNS/ChapterII/ParallelDualCurrentMaps.lean#L57)・[`LinearPull.lfCurrentMap`](../ANNS/ChapterII/ParallelDualCurrentMaps.lean#L73)・[`LinearPull.compactCurrentMap`](../ANNS/ChapterII/ParallelDualCurrentMaps.lean#L65) はそれぞれ開集合の試験形式、LF 位相を持つ試験形式、滑らかな形式全体への作用の連続転置です。

* 向きの一致 [`LinearPull.SameOrientation`](../ANNS/ChapterII/ParallelDualIntegral.lean#L60) の下で [`LinearPull.integration_square`](../ANNS/ChapterII/ParallelDualDiagrams.lean#L68) が層の複体上の積分と係数の射の可換性を与えます。[`LinearPull.current_formula`](../ANNS/ChapterII/ParallelDualOrdinary.lean#L72) と [`LinearPull.compact_current_formula`](../ANNS/ChapterII/ParallelDualCompact.lean#L77) で式 (85) と台付き比較の自然性を使えます。[`LinearPull.forget_geometric`](../ANNS/ChapterII/ParallelDualGeometric.lean#L72) は向きの指定なしで台を忘れる写像と可換です。
* [`LinearPull.current_exact`](../ANNS/ChapterII/ParallelDualOrdinaryExact.lean#L68) と [`LinearPull.compact_current_exact`](../ANNS/ChapterII/ParallelDualCompactExact.lean#L68) はカレントの長完全列です。[`LinearPull.current_boundary_forget`](../ANNS/ChapterII/ParallelDualBoundary.lean#L70) が二つの接続射を比較します。

### 平坦係数の短完全列

* 三つの束の階数や構造群は異なっても構いません。[`LinearPull.FiberwiseExact`](../ANNS/ChapterII/FlatSequenceShort.lean#L43) は平坦な射 P・Q について、各点での単射性・完全性・全射性だけを要求します。[`LinearPull.shortExact_iff`](../ANNS/ChapterII/FlatSequenceShort.lean#L69) で平行切断の層の短完全性と同値になります。
* [`LinearPull.ordinary_exact`](../ANNS/ChapterII/FlatSequenceOrdinary.lean#L58) と [`LinearPull.compact_exact`](../ANNS/ChapterII/FlatSequenceCompact.lean#L65) は二つの長完全列を与えます。[`LinearPull.forget_boundary`](../ANNS/ChapterII/FlatSequenceForget.lean#L48) は台を忘れる写像との可換性です。係数の接続射は複素線形です。
* 閉形式 w に対して Qb = w となる b を取り、Pu = Db を解くと接続類は [u] です。[`LinearPull.boundary_representative`](../ANNS/ChapterII/FlatSequenceRepresentative.lean#L61) と [`LinearPull.compactBoundary_representative`](../ANNS/ChapterII/FlatSequenceCompactRepresentative.lean#L61) は b と u の存在まで示します。手元の b・u を使うときは [`LinearPull.boundary_d`](../ANNS/ChapterII/FlatSequenceDifferentiate.lean#L50) と [`LinearPull.compactBoundary_d`](../ANNS/ChapterII/FlatSequenceCompactDifferentiate.lean#L50) を使えます。コンパクト台付きでは b・u にもコンパクト台を課します。[`LinearPull.boundary_refinement`](../ANNS/ChapterII/FlatSequenceCech.lean#L68) は II.3.80 の Čech 計算とつなぎます。
* 証明では平坦な大域分裂を仮定しません。[`Rect.inverse_near`](../ANNS/ChapterII/ParallelLinearLocalLift.lean#L47) で局所的に像から持ち上げ、[`LinearPull.row_exact`](../ANNS/ChapterII/FlatSequenceRowExact.lean#L46) と核の非輪状性から [`LinearPull.family_short`](../ANNS/ChapterII/FlatSequenceShortForms.lean#L56) を得ます。一つの持ち上げから符号を確認する一般の補題は [`boundary_lift`](../ANNS/ChapterII/ResolutionRowRepresentative.lean#L36) です。

## 比較写像と符号

* II.3.49 と Appendix A.1.5 の符号は [`canonical`](../ANNS/ChapterII/ResolutionSignCanonical.lean#L35) と [`remark_A_1_5`](../ANNS/ChapterII/CechSignCompute.lean#L80) で照合できます。全微分に `δ + (−1)ᵖ d` を使い、単射分解での比較を基準に取ります。
* II.3.79 の [`theorem_3_79_ii`](../ANNS/ChapterII/CechLerayComparison.lean#L68) などから Čech 比較を利用できます。II.3.80 では接続射、II.3.81 では特異コホモロジーとの自然性も扱います。II.3.82・83 の分解を通る証明には、三角形分割も良い被覆の指定も不要です。
* 章末問題 II.2 の符号は [`exercise_II_2_period`](../ANNS/ChapterII/AnnularPeriod.lean#L93) で確かめられます。この規約では接続類の値は巻数の負です。正の向きの座標ループでの値は −1 です。II.3 の [`exercise_II_3_sum`](../ANNS/ChapterII/ThreeArcsQuotient.lean#L48) では Appendix の三つの弧を使います。

## 環付き空間と局所自由層

* II.3.103 の [`RankDescent.classification`](../ANNS/ChapterII/RankDescentClassification.lean#L60) は固定階数の局所自由層を遷移行列で分類します。階数 1 では [`RankDescent.lineClassification`](../ANNS/ChapterII/RankDescentLine.lean#L60) から II.3.104 の可逆層と Čech H¹ の対応に移れます。
* 階数が点ごとに変わる場合は [`GeometricDescent.Continuous.byRank`](../ANNS/ChapterII/GeometricDescentByRank.lean#L36) と [`GeometricDescent.Smooth.byRank`](../ANNS/ChapterII/GeometricDescentByRank.lean#L66) を使い、局所定数な階数関数の各レベル集合で束を復元できます。[`GeometricPic.Smooth.toContinuous_eq`](../ANNS/ChapterII/GeometricPicCoefficients.lean#L83) は滑らかな線束から連続な線束への対応を記述します。[`GeometricPic.Continuous.flat_iff_power`](../ANNS/ChapterII/GeometricPicFlat.lean#L87) では、一次ホモロジーの有限生成性などの仮定の下で、平坦構造の存在と正のテンソル冪の自明性を比較します。
* [`FramePullback.transition`](../ANNS/ChapterII/FramePullbackTransition.lean#L47) は引き戻した遷移行列を計算します。[`BundleBaseChange.Smooth.iso`](../ANNS/ChapterII/BundleBaseChangeSmooth.lean#L61) は滑らかな束の引き戻しと切断層の引き戻しを比較します。[`PointFiber.fiberLinearEquiv`](../ANNS/ChapterII/PointFiberLinear.lean#L53) は点への引き戻しを剰余体上のファイバーと同定します。有限局所自由層の射に対し [`PointFiber.epi_iff`](../ANNS/ChapterII/PointFiberNakayama.lean#L60)・[`PointFiber.iso_iff`](../ANNS/ChapterII/PointFiberSplit.lean#L71) で全射性・同型性を判定できます。
* [`TensorStalk.tensorEquiv`](../ANNS/ChapterII/TensorStalkComparison.lean#L48) は層化したテンソル積の茎を茎のテンソル積と同定します。[`StalkBasis.basis`](../ANNS/ChapterII/StalkBasisFree.lean#L56) と [`StalkBasis.repr_germ`](../ANNS/ChapterII/StalkBasisFree.lean#L68) は無限階数でも局所基底の芽が基底となることと、その展開係数を与えます。
* II.3.105 の平坦性は [`TensorStalk.flat_iff`](../ANNS/ChapterII/TensorStalkCriterion.lean#L60) で各点の条件に帰着します。II.3.107 の [`PullbackStalk.proposition_3_107_iff`](../ANNS/ChapterII/PullbackStalkCriterion.lean#L60) と [`PullbackStalk.exact_iff`](../ANNS/ChapterII/PullbackStalkConverse.lean#L60) は引き戻しの完全性と、係数加群の平坦性および各茎での平坦性との同値を与えます。II.3.106 の注意のとおり、これは平坦接続とは別の概念です。
* II.3.108 は連続・滑らかな束について切断層と内部 Hom を使い、H¹ の消滅から右逆を構成します。[`BundleSections.proposition_3_108_i`](../ANNS/ChapterII/BundleSheafQuotient.lean#L40) と [`BundleSections.proposition_3_108_ii`](../ANNS/ChapterII/BundleSheafQuotient.lean#L64) から両方の型を確認できます。

### 局所基底、引き戻し、完全列

* [`FreeGerms.equiv`](../ANNS/ChapterII/FreeGermsEquivalence.lean#L73) は無限階数も許して、自由層の局所表示と茎の基底による条件を結びます。[`FreeGerms.Family.generates_iff`](../ANNS/ChapterII/FreeFamilyFinite.lean#L32) は生成系を各点で判定します。[`HomGerm.realize_basis`](../ANNS/ChapterII/HomGermFrame.lean#L42) は有限局所自由層の一つの茎で指定した基底を近傍に延長します。
* [`TensorHom.adjunction`](../ANNS/ChapterII/TensorHomAdjunction.lean#L64) はテンソル積と内部 Hom の随伴です。引き戻しとテンソル積の交換には [`PullbackTensor.iso`](../ANNS/ChapterII/PullbackTensorCompare.lean#L74)、始域が有限局所自由な内部 Hom の引き戻しには [`PullbackHom.iso`](../ANNS/ChapterII/PullbackHomIso.lean#L55) を使います。商が平坦な短完全列を引き戻すには [`PullbackStalk.short_pullback`](../ANNS/ChapterII/PullbackStalkShortExact.lean#L43) を参照してください。
* [`FreeGerms.Sequence.rank_add`](../ANNS/ChapterII/FreeExactRank.lean#L48) は短完全列における階数の加法性を与えます。局所環付き空間上で有限局所自由層の間の全射を与えた場合、[`FreeGerms.Sequence.kernel_locallyFree`](../ANNS/ChapterII/FreeExactKernel.lean#L68) から核の有限局所自由性が従います。

### 分裂の障害を計算する

* 切断を局所的に持ち上げたときの差は [`gap_ofSections`](../ANNS/ChapterII/SectionObstructionSections.lean#L46) で「後の持ち上げから先の持ち上げを引く」順です。[`global`](../ANNS/ChapterII/SectionObstructionRefine.lean#L47) はこの Čech 類の像を導来関手の接続類と同定します。
* 局所的な分裂の差には [`SplittingClass.Lifts.difference_comp`](../ANNS/ChapterII/SplittingClassDifference.lean#L44) を使います。[`SplittingClass.Lifts.correctable_iff`](../ANNS/ChapterII/SplittingClassCech.lean#L67) と [`SplittingClass.split_iff`](../ANNS/ChapterII/SplittingClassLift.lean#L54) により、同じ被覆上での補正の可否と大域的な分裂を判定できます。
* [`HomExt.derived`](../ANNS/ChapterII/HomExtDerived.lean#L31) は始域が有限局所自由のとき、加群の層の Ext と内部 Hom のコホモロジーを全次数で同定します。[`HomExt.leray`](../ANNS/ChapterII/HomExtLeray.lean#L40) が Leray 被覆での計算、[`HomExt.cech_extClass`](../ANNS/ChapterII/HomExtCech.lean#L41) が局所分裂からの拡大類の公式です。[`HomExt.classification`](../ANNS/ChapterII/HomExtExtensions.lean#L34) は拡大の同型類と H¹ の対応を与えます。抽象的な Ext¹ での分類は [`classification`](../ANNS/ChapterII/ExtensionQuotient.lean#L54) を使います。

## II.3.117 の平坦直線束の延長

コンパクト部分集合と T₃ 空間には [`example_3_117`](../ANNS/ChapterII/FlatExtensionLines.lean#L45) が使えます。ここでの一意性は、必要なら二つの近傍を共通の小さな近傍に縮めた後の平坦同型までです。

* Chapter I の三角形分割とその部分複体を与えた場合は、[`subcomplex_basis`](../ANNS/ChapterII/FaceNeighborhoodSubcomplex.lean#L56) が部分複体を固定する強変形レトラクトを備えた開近傍の基本系を構成します。この証明では部分複体のコンパクト性は不要です。実現には重心座標から来る積位相を使います。
* [`example_3_117_cofinal`](../ANNS/ChapterII/FaceNeighborhoodLines.lean#L45) では、指定された近傍の中で一つの開近傍を選び、その上で複素数の乗法群のどの部分群を選んでも平坦直線束を延長できます。一意性はこの開近傍上で成立します。
* [`extension_singular`](../ANNS/ChapterII/FaceNeighborhoodSquare.lean#L65) が層と特異コホモロジーの間で制限の逆を比較します。[`byRetraction_derived`](../ANNS/ChapterII/FaceNeighborhoodCompatibility.lean#L60) は延長の層コホモロジー類、[`pic_flat`](../ANNS/ChapterII/FaceNeighborhoodPic.lean#L56) と [`extend_chern`](../ANNS/ChapterII/FaceNeighborhoodTopological.lean#L61) は対応する連続関数の可逆層と第一 Chern 類の公式です。

## II.3.111・118 の有限被覆と極限位相

* mathlib の CW 部分複体を使う場合、[`of_cells`](../ANNS/ChapterII/FaceNeighborhoodCells.lean#L58) は Chapter I の単体構造から上の部分複体条件を導きます。[`example_3_117_cells`](../ANNS/ChapterII/FaceNeighborhoodCW.lean#L31) が直線束の延長、[`tower_cells`](../ANNS/ChapterII/FaceNeighborhoodCW.lean#L38) がコンパクトな場合の入れ子状の近傍と有限被覆を与えます。
* [`good_sequence`](../ANNS/ChapterII/FaceNeighborhoodSequence.lean#L62) は三角形分割を与えた空間の任意のコンパクト集合について、各段の開集合の閉包を前段の被覆の中に収め、どの近傍被覆もいずれ細分する列を構成します。[`with_retracts`](../ANNS/ChapterII/FaceNeighborhoodTower.lean#L58) では部分複体の場合に各段の間に強変形レトラクト近傍を挟みます。
* この列は全次数と複数の係数に共通です。定数係数には [`constant_leray`](../ANNS/ChapterII/FaceNeighborhoodTower.lean#L38)、平坦束の平行切断には [`parallel_leray`](../ANNS/ChapterII/FaceNeighborhoodParallel.lean#L38) が II.3.111 の有限 Leray 細分条件を証明します。[`parallel_limit`](../ANNS/ChapterII/FaceNeighborhoodParallelSpaces.lean#L68) はこの場合の II.3.118 の比較です。
* 元の II.3.118 のように、選んだ交わりだけに Fréchet 構造を指定するときは [`OnOpens.Used`](../ANNS/ChapterII/CechSectionChosen.lean#L50)・[`OnOpens.extend`](../ANNS/ChapterII/CechSectionInitial.lean#L66) が使えます。指定した開集合間の制限写像の連続性を仮定し、[`OnOpens.initial_eq`](../ANNS/ChapterII/CechSectionInitial.lean#L53) で各一様構造が保存されます。他の開集合には指定された小さい開集合への制限による始位相を入れます。
* [`StrictPresentation.isFinal`](../ANNS/ChapterII/CechLimitReal.lean#L44) は複素線形写像による終位相を Chapter I の実局所凸の条件につなぎます。strict という仮定の下で、[`StrictPresentation.closed_embedding`](../ANNS/ChapterII/CechLimitBounded.lean#L55)・[`StrictPresentation.complete_uniform`](../ANNS/ChapterII/CechLimitBounded.lean#L42)・[`StrictPresentation.bounded_iff`](../ANNS/ChapterII/CechLimitBounded.lean#L74) から各段の閉埋め込み、完備性、有界集合の判定が得られます。
* 各段の Čech 商が有限次元かつ Hausdorff なら、制限写像に核があっても [`Sequence.image_presentation`](../ANNS/ChapterII/CechLimitImages.lean#L46) を使えます。極限における各段の像が strict LF 表示を与えます。[`Sequence.bounded_cocycles`](../ANNS/ChapterII/CechLimitCocycles.lean#L31) は、極限での有界性と、一つの段で有界なコサイクルの集合を代表元として選べることの同値です。
* 定数係数と平坦ベクトル束の平行切断への適用は、[`constant_quotient`](../ANNS/ChapterII/FaceNeighborhoodConstantSpaces.lean#L63)・[`parallel_quotient`](../ANNS/ChapterII/FaceNeighborhoodParallelSpaces.lean#L57)・[`complete`](../ANNS/ChapterII/FaceNeighborhoodTowerCenter.lean#L50)・[`bounded`](../ANNS/ChapterII/FaceNeighborhoodTowerBounded.lean#L34) を参照してください。ここでは平坦束の階数と定数係数の次元を有限とします。

<a id="exercises"></a>

## Appendix の解答と Lean

本文と Appendix には ANNS の印刷ページを示します。PDF のページ番号も `--json` の `printed_page`・`pdf_page` と `appendix_solution` で確認できます。リンク先は各解答の入口です。

| 番号 | 内容 | 本文 | Appendix | Lean |
| --- | --- | ---: | ---: | --- |
| II.2.3 | グラフ行列の符号と整数解の初等証明 | 219 | 871 | [`mini_exercise_2_3_sign`](../ANNS/ChapterII/GraphElementary.lean#L74)<br>[`mini_exercise_2_3_real`](../ANNS/ChapterII/GraphElementary.lean#L82)<br>[`mini_exercise_2_3_integer`](../ANNS/ChapterII/GraphElementary.lean#L106) |
| II.2.4 | 正の対角シフトによる符号判定 | 219 | 871 | [`mini_exercise_2_4_integer`](../ANNS/ChapterII/GraphShiftExercises.lean#L186)<br>[`mini_exercise_2_4_real`](../ANNS/ChapterII/GraphShiftExercises.lean#L176)<br>[`mini_exercise_2_4_sign`](../ANNS/ChapterII/GraphShiftExercises.lean#L155) |
| II.3.2 | 反対圏の圏公理と反変性 | 223 | 872 | [`mini_exercise_3_2`](../ANNS/ChapterII/OppositeExercises.lean#L44)<br>[`mini_exercise_3_2_associativity`](../ANNS/ChapterII/OppositeExercises.lean#L39)<br>[`mini_exercise_3_2_comp`](../ANNS/ChapterII/OppositeExercises.lean#L31)<br>[`mini_exercise_3_2_id`](../ANNS/ChapterII/OppositeExercises.lean#L28)<br>[`mini_exercise_3_2_identity_laws`](../ANNS/ChapterII/OppositeExercises.lean#L35) |
| II.3.26 | 始対象・終対象による極限と最大元を持つ有向集合 | 246 | 873 | [`mini_exercise_3_26_i`](../ANNS/ChapterII/EndpointLimits.lean#L24)<br>[`mini_exercise_3_26_ii`](../ANNS/ChapterII/EndpointLimits.lean#L44)<br>[`mini_exercise_3_26_iii_colimit`](../ANNS/ChapterII/EndpointLimits.lean#L72)<br>[`mini_exercise_3_26_iii_limit`](../ANNS/ChapterII/EndpointLimits.lean#L77) |
| II.3.29 | 座標軸の持ち上げと接ベクトルによる等化子の不存在 | 247 | 875 | [`mini_exercise_3_29`](../ANNS/ChapterII/SmoothEqualizer.lean#L60)<br>[`no_smooth_lifts`](../ANNS/ChapterII/CrossingManifold.lean#L27) |
| II.3.37 | 冪集合の像・逆像の随伴と反例 | 252 | 876 | [`mini_exercise_3_37_i`](../ANNS/ChapterII/SetAdjunctionExercise.lean#L42)<br>[`mini_exercise_3_37_ii_counterexample`](../ANNS/ChapterII/SetAdjunctionExercise.lean#L51)<br>[`mini_exercise_3_37_iii`](../ANNS/ChapterII/SetAdjunctionExercise.lean#L45)<br>[`mini_exercise_3_37_iv`](../ANNS/ChapterII/SetAdjunctionExercise.lean#L48) |
| II.3.88 | 整数係数から複素係数への単射と平坦複素直線束の位相的自明性 | 294 | 878 | [`mini_exercise_3_88_i_lc`](../ANNS/ChapterII/FlatChernLocally.lean#L44)<br>[`mini_exercise_3_88_ii_lc`](../ANNS/ChapterII/FlatChernLocally.lean#L64)<br>[`mini_exercise_3_88_i`](../ANNS/ChapterII/TransitionSheaf.lean#L94)<br>[`mini_exercise_3_88_ii`](../ANNS/ChapterII/TransitionTriangulated.lean#L87) |
| II.3.94 | 複素局所環付き空間の圏・射の合成 | 297 | 879 | [`mini_exercise_3_94`](../ANNS/ChapterII/RingedCategory.lean#L81)<br>[`compatible_iff`](../ANNS/ChapterII/RingedCategory.lean#L60)<br>[`comp_sharp`](../ANNS/ChapterII/RingedCategory.lean#L96)<br>[`comp_stalk`](../ANNS/ChapterII/RingedCategory.lean#L100)<br>[`comp_local`](../ANNS/ChapterII/RingedCategory.lean#L104) |
| II.Ex.1 | 平面の ∂̄ 方程式と Dolbeault 完全列 | 328 | 880 | [`exercise_II_1_i`](../ANNS/ChapterII/CauchyOperator.lean#L57)<br>[`exercise_II_1_ii_analytic`](../ANNS/ChapterII/DolbeaultAnalytic.lean#L36)<br>[`exercise_II_1_iii_analytic`](../ANNS/ChapterII/DolbeaultAnalytic.lean#L44) |
| II.Ex.2 | 環状域の正則指数列・接続射と巻数の負号 | 328 | 883 | [`exercise_II_2_i_derived`](../ANNS/ChapterII/AnnulusBoundaryExercise.lean#L43)<br>[`exercise_II_2_ii_derived`](../ANNS/ChapterII/AnnulusBoundaryExercise.lean#L68)<br>[`exercise_II_2_period`](../ANNS/ChapterII/AnnularPeriod.lean#L93)<br>[`exercise_II_2_contour`](../ANNS/ChapterII/AnnularLogIntegral.lean#L45) |
| II.Ex.3 | 細分の単射性・全射性の反例・Leray 被覆 | 329 | 886 | [`exercise_II_3_i`](../ANNS/ChapterII/CechRefinementInjective.lean#L66)<br>[`exercise_II_3_ii`](../ANNS/ChapterII/CechRefinementInjective.lean#L75)<br>[`exercise_II_3_iii`](../ANNS/ChapterII/ThreeArcsQuotient.lean#L63)<br>[`exercise_II_3_iv_canonical`](../ANNS/ChapterII/CechRefinementCriterion.lean#L27)<br>[`exercise_II_3_v`](../ANNS/ChapterII/CechLerayRefinement.lean#L36) |

### 小問ごとの使い方

* II.2.3 は Appendix が指す [KUed2] の議論を使います。II.2.4 は対角成分を一様にずらして非負行列に帰着します。どちらも最大固有値に対する符号判定と実数解・整数解を区別して引用できます。
* II.3.2 で反対圏を二回取る操作は標準的な圏同値で表しています。II.3.26 (iii) は極限と余極限の両方、II.3.37 (ii) は像と共通部分の交換が失敗する反例です。
* II.3.88 の最初の二つのリンクは局所可縮版、後の二つは三角形分割を与える版です。II.3.94 の [`LocRingSpC.mini_exercise_3_94`](../ANNS/ChapterII/RingedCategory.lean#L81) は圏構造を与えるインスタンスです。[`LocRingSpC.isoEquiv`](../ANNS/ChapterII/RingedCompatibleIso.lean#L53) と [`LocRingSpC.mini_exercise_3_94_isIso`](../ANNS/ChapterII/RingedCompatibleIso.lean#L62) では基礎の局所環付き空間の同型が複素定数を保つ条件を使います。
* 章末問題 II.1 の (ii) と (iii) には正則関数の層そのものを使う版を掲げました。[`inverse_analytic`](../ANNS/ChapterII/DolbeaultAnalytic.lean#L47) では商の元から接続射でコホモロジー類に戻れます。
* II.2 と II.3 (iii) をつなぐ例が [`exponential_compare`](../ANNS/ChapterII/ThreeArcsExponential.lean#L35) です。環状域で零点を持たない正則関数の接続類を単位円周に制限し、三つの弧上の値を「巻数の負、0、0」として表します。座標関数では [`coordinate_representative`](../ANNS/ChapterII/ThreeArcsExponential.lean#L47) の通り (−1, 0, 0) です。[`logarithm_iff_cech`](../ANNS/ChapterII/ThreeArcsLogarithm.lean#L41) は、この類の消滅と環状域上の正則対数の存在が任意の細分で同値であることを示します。
* II.3 の表の五つのリンクは順に (i)–(v) です。(iv) では II.3.79 の標準比較射を使い、[`kappa_injective_iff`](../ANNS/ChapterII/CechRefinementCriterion.lean#L76) でパラコンパクト Hausdorff 空間における逆向きも得ます。(v) の粗い被覆が Leray なら、[`exercise_II_3_v_split`](../ANNS/ChapterII/CechLerayRetraction.lean#L44) と [`refinedSummands`](../ANNS/ChapterII/CechLeraySummands.lean#L40) が左逆写像と直和分解を与えます。補空間は細かい被覆の比較射の核であり、1 次では消えます。[`coarse_not_leray`](../ANNS/ChapterII/ThreeArcsLeray.lean#L29) は、(iii) の反例でこの仮定が満たされないことを示します。

<a id="examples"></a>

## 検証済みの利用例

各リンク先の Lean ファイルは単独で型検査しています。リポジトリのルートから `lake env lean Examples/CompactIntegrationFormula.lean` のように実行できます。

| 番号 | 例 |
| --- | --- |
| II.3.65・II.3.66・II.3.83 | [平坦係数の微分形式とカレントの分解、式 (85)](../Examples/FlatSheafResolutions.lean) |
| II.3.73 | [コンパクト台の比較同型と試験形式](../Examples/CompactFlatResolutions.lean) |
| II.3.65・II.3.73・II.3.82 | [平坦な大域枠を持つ直線束とスカラー係数の比較](../Examples/FixedFlatFrame.lean) |
| II.3.73 | [コンパクト台の代表元を任意の滑らかな試験形式と積分](../Examples/CompactIntegrationFormula.lean) |
| II.3.65・II.3.73 | [台を忘れる写像と周期の整合性](../Examples/ForgetFlatSupport.lean) |
| II.3.65・II.3.73 | [コンパクト集合の増大列を替えたときの比較](../Examples/FlatIntegrationChoices.lean) |
| II.3.61・II.3.67 | [開部分空間の層コホモロジーと制限](../Examples/IntrinsicRestrictions.lean) |
| II.3.69・II.3.74 | [開部分空間におけるコンパクト台と零延長](../Examples/IntrinsicCompactSupports.lean) |
| II.3.67・II.3.73・II.3.74 | [領域上の微分形式とカレントの比較](../Examples/RegionCohomology.lean) |
| II.3.67・II.3.74 | [開部分空間の Mayer–Vietoris 列と積分](../Examples/OpenFlatMayerVietoris.lean) |
| II.3.74 | [コンパクト台の接続射と符号](../Examples/FlatCompactMayerVietoris.lean) |
| II.3.71・II.3.72・II.3.73 | [台を拡大する写像とコンパクト台コホモロジーの極限](../Examples/CompactStages.lean) |
| II.3.72・II.3.73 | [無限遠での芽とコンパクト台への接続射](../Examples/CohomologyAtInfinity.lean) |
| II.3.86・II.3.87・II.3.88 | [第 1 Chern 類と平坦化・自明化の条件](../Examples/FlatChernCriterion.lean) |
| II.3.103・II.3.104 | [遷移行列の貼り合わせと局所自由層の分類](../Examples/GluingVectorSheaves.lean) |
| II.3.103 | [連続・滑らかなベクトル束と切断層](../Examples/NativeVectorSheaves.lean) |
| II.3.103・II.3.108 | [双対束・準同型束の切断とテンソル積](../Examples/BundleDualAndHom.lean) |
| II.3.103・II.3.105 | [テンソル積の茎、無限階数の基底、平坦性](../Examples/TensorAndStalks.lean) |
| II.3.99・II.3.107 | [引き戻しの茎と完全性の同値条件](../Examples/PullbackOnStalks.lean) |
| II.3.103・II.3.108 | [内部 Hom とコホモロジーによる分裂](../Examples/InternalHomSplitting.lean) |
| II.3.108 | [切断層による連続・滑らかな右逆の構成](../Examples/SectionSheafSplitting.lean) |
| II.Ex.2・II.3.84 | [対数微分、正の向きの周回と接続類の符号](../Examples/AnnularArgument.lean) |
| II.Ex.1・II.Ex.2・II.Ex.3 | [Dolbeault 商、指数列、円周の三つの弧の計算](../Examples/CechExerciseSolutions.lean) |
| II.3.103 | [階数が変わる層を開閉部分集合ごとに復元](../Examples/VaryingRank.lean) |
| II.3.104 | [可逆層の同型類、元の直線束の切断、滑らかさを忘れる同型と Chern 類](../Examples/PicardAndLines.lean) |
| II.3.103 | [内部 Hom と双対の茎、芽からの基底判定](../Examples/GermDuality.lean) |
| II.3.103・II.3.104・II.3.88 | [層と Chern 類の引き戻し、平坦な直線束とテンソル冪](../Examples/PullbackAndChern.lean) |
| II.3.95・II.3.98・II.3.99・II.3.103・II.3.107・II.3.108・II.3.110 | [茎・ファイバー・点への引き戻しと中山の補題](../Examples/PointFibers.lean) |
| II.3.99・II.3.103・II.3.108 | [切断層とベクトル束の引き戻し、滑らかさを忘れる係数拡大](../Examples/PullbackBundles.lean) |
| II.3.65・II.3.73・II.3.83 | [平坦束の被覆と局所表示を変えたときの比較写像](../Examples/FlatChanges.lean) |
| II.3.66・II.3.69・II.3.73 | [係数環の制限と台付きコホモロジー](../Examples/RestrictionOfScalars.lean) |
| II.3.58・II.3.66・II.3.73 | [係数を扱う三つの圏と比較写像](../Examples/AmbientCategories.lean) |
| II.3.65・II.3.73・II.3.83 | [滑らかな写像による引き戻しと固有写像のコンパクト台](../Examples/SmoothPullback.lean) |
| II.3.69・II.3.73 | [任意の台の族と引き戻しの合成、Ext との比較](../Examples/PullbackWithSupports.lean) |
| II.3.65・II.3.73・II.3.83 | [局所系の射から階数の異なる平坦束の間の射を復元](../Examples/ParallelMorphisms.lean) |
| II.3.65・II.3.73・II.3.80・II.3.83 | [平坦係数の短完全列と二つの接続射](../Examples/FlatCoefficientSequence.lean) |
| II.3.65・II.3.73・II.3.83 | [閉形式の持ち上げの存在と正符号の接続類](../Examples/FlatBoundary.lean) |
| II.3.65・II.3.73・II.3.83 | [双対係数のテスト形式とカレント上の転置作用](../Examples/CurrentTranspose.lean) |
| II.3.99・II.3.103・II.3.107・II.3.108 | [引き戻しとテンソル積・内部 Hom・双対、平坦な商と短完全列](../Examples/SheafBaseChange.lean) |
| II.3.103・II.3.108 | [無限階数の局所基底、有限型と短完全列](../Examples/LocalGenerators.lean) |
| II.3.103・II.3.108 | [同型が成り立つ開集合と全射の核の局所自由性](../Examples/NearbyBases.lean) |
| II.3.80・II.3.108 | [局所分裂の差と同じ被覆上での補正](../Examples/LocalSplittings.lean) |
| II.3.47・II.3.61・II.3.79・II.3.108 | [Ext と内部 Hom のコホモロジー、短完全列の分類](../Examples/ExtensionsAndCech.lean) |
| II.3.117 | [部分複体を固定する変形レトラクト近傍と平坦直線束の延長](../Examples/RetractNeighborhoods.lean) |
| II.3.81・II.3.104・II.3.117 | [近傍からの制限写像とその逆写像](../Examples/NearbyCohomology.lean) |
| II.3.111・II.3.117・II.3.118 | [CW 部分複体の変形レトラクトと有限 Leray 被覆の列](../Examples/NestedLerayCovers.lean) |
| II.3.118 | [選んだ有限交叉にだけ Fréchet 構造を指定](../Examples/ChosenIntersections.lean) |
| II.3.118 | [strict LF 極限の完備性と有界集合](../Examples/StrictCechLimits.lean) |
| II.3.118 | [有界なコホモロジー類に対して一つの段で有界なコサイクルを選ぶ](../Examples/BoundedCocycles.lean) |
| II.3.65・II.3.111・II.3.118 | [平坦ベクトル束の平行切断の有限 Leray 細分と極限の完備性](../Examples/FlatLerayStages.lean) |
| II.3.94 | [複素局所環付き空間の圏と逆射の構成](../Examples/ComplexRingedCategory.lean) |
| II.3.79・II.Ex.3 | [Leray 被覆からの細分と比較射の核による直和分解](../Examples/LeraySplitting.lean) |
| II.Ex.2・II.Ex.3 | [三つの弧の任意の細分で巻数と対数の存在を判定する](../Examples/RefinedWinding.lean) |

<a id="inputs"></a>

## 仮定と出典

* 証明の対象は ANNS v1.2 の番号付き項目と章末問題です。件数は項目ごとの集計です。定義と記号、番号の付かない解説、別プロジェクトの項目を証明件数に加えていません。
* 多様体については Chapter I の有限次元、Hausdorff、σ コンパクトな設定を使います。座標や平坦な遷移関数など、定理の型に現れるデータを確認してから適用してください。向きはカレントとの比較を行う際に指定します。各項目の仮定と対応範囲は [番号別早見表](CHAPTER_II_LOOKUP.md) と宣言の型を参照してください。
* mathlib は [lake-manifest.json](../lake-manifest.json) のリビジョンに固定しています。外部から移植した補題とライセンスは[再利用記録](CHAPTER_II_REUSE.md)にあります。Stacks の照合箇所には [01EP](https://stacks.math.columbia.edu/tag/01EP)、[01C6](https://stacks.math.columbia.edu/tag/01C6)、[01CB](https://stacks.math.columbia.edu/tag/01CB) があります。
* この版で新しい数学的公理や未証明の外部入力は登録していません。[公理の検査](../Verification/AxiomAudit.lean)は許可リストを使い、宣言の依存先もたどります。検査結果は[検証記録](VERIFICATION.md)にあります。
