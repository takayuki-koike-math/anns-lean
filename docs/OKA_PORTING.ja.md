# Round84 からの移植と一般化

Oka の移植記録から、上田理論で使った議論とその一般化に関する箇所を抜粋しました。以下の版番号は Oka のものです。ANNS での収録範囲は[第III章の案内](CHAPTER_III.ja.md)をご覧ください。

基にしたのは上田プロジェクトの保存版 Round 84（2026年12月7日）です。下表の右欄は `LeanProjects/UedaTypeLinearization/UedaTypeLinearization/` からの相対パスで、拡張子 `.lean` を省略しています。[参照ファイルの SHA-256](Round84.sha256) は移植元の照合用です。ビルド時には参照しません。

| Oka | 証明の流れと変更点 | 元の主なファイル |
|---|---|---|
| [Circle](../Oka/Circle.lean)、[Family](../Oka/Family.lean) | 円周積分の作用素と核関数を再利用。コンパクトな変数を残したまま次元帰納法を行い、有限次元の複素微分可能性から解析性を導く。 | `Analyticity/CircleFunctional`<br>`Analyticity/DoubleCauchyKernel` |
| [Germ](../Oka/Germ.lean) | 係数の芽と全変数の芽を同じ `HolGerm` で扱う。点の平行移動、積の零因子、単元を処理する。 | `Background/AnalyticCoefficientGerms`<br>`Background/AnalyticPlaneGerms`<br>`Oka/PlaneGermTransport`<br>`Oka/PlanePolynomialGerms` |
| [Bounded](../Oka/Bounded.lean)、[Slope](../Oka/Slope.lean) | 有界正則関数の完備性と差商の評価を移植。最後の変数が 0 の超平面を含めて差商が全変数で解析的であることを示す。 | `Preparation/BoundedHolomorphic`<br>`Preparation/FixedPointDivision`<br>`Preparation/ParametricSlope`<br>`Preparation/SlopeAlgebra` |
| [Taylor](../Oka/Taylor.lean)、[Preparation](../Oka/Preparation.lean) | 最後の変数の Taylor 係数と剰余作用素を使う。基底の次元によらない収縮写像の証明にまとめる。 | `Preparation/BoundedTaylorDivision`<br>`Preparation/PolynomialSlopes`<br>`Preparation/NormalizedDivision`<br>`Preparation/CompactShrinking`<br>`Preparation/ContractingDomain`<br>`Preparation/GermPreparation`<br>`Preparation/DivisionUniqueness` |
| [Polynomial](../Oka/Polynomial.lean)、[Division](../Oka/Division.lean) | 係数環から積空間への評価、Weierstrass 除法、整除の判定とモニック多項式の局所因子を整備する。 | `Background/FiniteCoefficientPolynomial`<br>`LocalExtension/UniformRootSeparation`<br>`LocalExtension/MonicRootLocalization`<br>`Preparation/PolynomialRepresentatives`<br>`Preparation/DistinguishedDivision`<br>`Preparation/DistinguishedDivisibility`<br>`Oka/MonicLocalFactor` |
| [Relations](../Oka/Relations.lean) | 行数の帰納法を空間の次元に依存しない形にする。任意の有限添字集合と任意の中心点を扱う。 | `Oka/PlaneRelationRepresentatives`<br>`Oka/PlaneMatrixRelations`<br>`Oka/OneVariableMatrixRelations`<br>`Oka/PreparedPlaneRelations` |
| [PolynomialRelations](../Oka/PolynomialRelations.lean)、[CoefficientMatrix](../Oka/CoefficientMatrix.lean) | 次数を抑えた関係式の係数を並べて基底上の行列にし、近傍内の全点で同じ生成族を使う。 | `Oka/BoundedPolynomialRelations`<br>`Oka/TranslatedPolynomialRelations`<br>`Oka/PolynomialCoefficientMatrix`<br>`Oka/UniformPolynomialRelations`<br>`Oka/PreparedPlaneRelations`<br>`Oka/PlanePolynomialGerms` |
| [Transport](../Oka/Transport.lean)、[Direction](../Oka/Direction.lean) | 最後の座標を摂動し、最後の成分が非零の正則方向を取る。有限族に同じ線形変換を施し、単元と座標変換を元に戻す。 | `Oka/PlaneGermTransport`<br>`Oka/PlaneRelationTransport`<br>`Oka/PlaneFirstCoherenceRelations`<br>`Preparation/RegularDirection`<br>`Oka/SimultaneousRegularDirection`<br>`Oka/FinitePreparation` |
| [Induction](../Oka/Induction.lean) | 零次元を複素線形代数で開始し、直積と連続線形同型によって任意の有限次元に帰納する。 | `Oka/PlaneRelationsAtOrigin`<br>`Oka/PlaneFirstCoherenceRelations` |
| [StructureSheaf](../Oka/StructureSheaf.lean)、[SectionValues](../Oka/SectionValues.lean)、[Coherent](../Oka/Coherent.lean) | 局所代表をもつ正則関数の環の層と連接性の定義を抽出する。開集合での解析性との同値、切断と関数の対応を確認する。 | `CoverConstruction/ConormalScalarSheaf`<br>`Background/AnalyticFunctionSheaves`<br>`Background/AnalyticFunctionRealization`<br>`Background/CoherentAnalyticModules`<br>`Coherence/PlaneSectionValues` |
| [SiteSections](../Oka/SiteSections.lean) | 自由加群の層の座標、核、切断の局所生成と有限型の判定を移植する。 | `Coherence/SiteFreeSections`<br>`Coherence/SiteKernelSections`<br>`Coherence/SiteGeneration`<br>`Coherence/SliceGeneration`<br>`Coherence/FreeVectors` |
| [KernelGeneration](../Oka/KernelGeneration.lean)、[FirstCoherence](../Oka/FirstCoherence.lean) | 自由加群の層からの射を正則関数の列に直し、関係式の生成族を核の切断へ移す。 | `Coherence/PlaneFreeMorphism`<br>`Coherence/PlaneRelationSections`<br>`Coherence/PlaneKernelGeneration`<br>`Coherence/PlaneStructureCoherence` |

## 第二定理で追加した部分

| Oka | 移植・一般化の内容 | 元の主なファイル |
|---|---|---|
| [RootControl](../Oka/RootControl.lean) | 低次係数のノルムの和で根の位置を評価する。基底と中心を一般化し、近傍内で根をまとめて制御する | `LocalExtension/MonicRootLocalization` |
| [IdealSheaf](../Oka/IdealSheaf.lean) | 消滅イデアルを制限写像の核として定義する。制限の局所全射性、短完全列、切断の点ごとの判定も収録 | `Background/AnalyticFunctionSheaves`<br>`Background/AnalyticFunctionRealization`<br>`Background/AnalyticRestrictionSequence`<br>`Background/AnalyticIdealSections`<br>`Background/CoherentAnalyticModules` |
| [OpenGeneration](../Oka/OpenGeneration.lean) | 局所的な切断の表示から有限型を導き、有限型部分加群に連接性を移す | `Coherence/OpenGeneration`<br>`Coherence/FiniteTypeSubobjects` |
| [IdealGeneration](../Oka/IdealGeneration.lean) | 一つの方程式を使う切断の生成証明を、任意個の関数を使う有限和に一般化した | `Coherence/IdealUniformGeneration`<br>`Coherence/IdealFiniteType` |

[ファイバー上の線形条件](../Oka/RootTests.lean)、[共通根の消去](../Oka/Elimination.lean)、[多項式への持ち上げ](../Oka/FibreLift.lean)、[有限射影](../Oka/Projection.lean)、[次元帰納法](../Oka/SecondInduction.lean) はOkaで組み立てた部分です。第一定理の準備・除法と関係式の証明を再利用しています。

[座標変換による関係式の移送](../Oka/ChartRelations.lean) と [消滅イデアルの移送](../Oka/ChartVanishing.lean) によって、両定理を複素多様体上でも使えるようにしました。元の上田版の `OkaSecondCoherence` に対応する曲面での型を SecondExamples の最後で検査しています。両プロジェクトの定義は名前空間が異なり、上田側のソースや依存関係には変更を加えていません。

## 第三定理と有限写像での再利用

0.2.0 版のライブラリ 37 ファイルのうち、35 ファイルは同じ内容です。次の 2 ファイルは、以前の定理を保ったまま消去計算を一般化しました。

- [RootTests](../Oka/RootTests.lean) では、解析集合上の有限個の線形条件を表す `Tests` を導入しました。これにより、消去の各段階で得た条件を保ったまま次の射影に進めます。従来の `roots_fixed` は `fixed_tests` に `Tests.restricts` を適用して得ます。
- [Elimination](../Oka/Elimination.lean) は、共通根上での消滅を `Tests` に変換する `eliminate_tests` と、第二定理から従来の `fibre_tests` を導く段階に分けました。

0.3.0 ではこの上に 108 ファイルを追加しました。上田プロジェクトから追加のソース移植はしていません。主な再利用箇所は次の通りです。

| 再利用した道具 | 今回の応用 |
|---|---|
| [準備定理](../Oka/Preparation.lean)、[除法](../Oka/Division.lean) | [有限ファイバー上の補間](../Oka/Interpolation.lean)、[解析的な芽の環の Noether 性](../Oka/Noetherian.lean) |
| [行列版の第一定理](../Oka/Induction.lean)、[第二定理の帰納法](../Oka/SecondInduction.lean) | [有限射影の像](../Oka/FiniteImage.lean)、[トレース行列の核](../Oka/TraceKernel.lean)、[弱正則関数の一様な有限生成](../Oka/UniformWeak.lean) |
| [自由加群の層とその切断](../Oka/SiteSections.lean)、[核の有限生成](../Oka/KernelGeneration.lean) | [第三定理](../Oka/ThirdCoherence.lean)、[被約解析集合上の第三定理](../Oka/IntrinsicThird.lean)、[有限写像の順像](../Oka/FiniteTransfer.lean) |

第三定理と正規化 および 高次順像の証明 に、数学的な各段階と Lean ファイルの対応をまとめています。

## 多重円板上の定理 A・B と延長での再利用

0.4.0 では 0.3.0 のライブラリ 145 ファイルをそのまま使い、57 ファイルを追加しました。証明の流れ に各段階での仮定を記載しました。

| 追加した箇所 | 保存版とこれまでの成果の使い方 |
|---|---|
| [積分](../Oka/SegmentIntegral.lean)、[差商](../Oka/Jump.lean)、[近似](../Oka/Runge.lean) | [パラメータを持つ正則関数族](../Oka/Family.lean) と [差商の解析性](../Oka/Slope.lean) を再利用しました。 |
| [連接層の切断](../Oka/Systems.lean)、[コンパクト集合の近傍での有限生成](../Oka/BrickGenerators.lean) | [第一連接性定理](../Oka/FirstCoherence.lean) と [有限写像の証明で使った関係式の処理](../Oka/SystemRelations.lean) を共通の有限生成の議論に使いました。 |
| [関数と切断の対応](../Oka/CartanExtension.lean) | `MinimalStrategyCore` の `LocallyHolomorphicOnSubset` と `Background/AnalyticFunctionRealization` の切断の構成をOkaの構造層に合わせました。`Background/CartanBAnalyticExtension` の制限写像を使う議論も一般化しました。 |
| [定理 B と延長](../Oka/CartanB.lean) | 保存版の `Background/CartanBAnalyticExtension` と同じく `Sheaf.H` で定理を表現します。対象領域には多重円板などの増大列を持つ開集合を取り、消滅自体を証明しました。消滅イデアルの連接性は [第二定理](../Oka/SecondCoherence.lean) を使います。 |
| [解析部分空間での消滅](../Oka/CartanFinite.lean) | [有限写像の順像の連接性](../Oka/FiniteGrauert.lean) と [第三定理](../Oka/IntrinsicThird.lean) によって、解析集合上の連接層、特に弱正則関数層へ消滅を移しました。 |

## 0.5.0 で追加した Stein 空間への拡張

0.4.0 の `Oka/` 直下の 202 ファイルをバイト単位で変えずに 64 ファイル追加しました。新しく書いた Stein 空間の定理 A・B は、上田プロジェクトから移植済みの切断・関係式の道具に加え、本ライブラリの第二連接性定理、有限写像の順像、開多重円板上の定理 A・B、Runge 近似を使っています。別の Lean プロジェクトでビルド中のモジュールを import する必要はありません。
