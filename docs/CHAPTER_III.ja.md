# 第III章　複素解析と複素幾何

[English](CHAPTER_III.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [全体の使い方](../README.ja.md)

[番号別早見表](CHAPTER_III_LOOKUP.md)には ANNS v1.2 の **143項目** を収録しています。[§1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=351) の45項目と、[§2](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=414) のうち III.2.1–95、163、164、169 の98項目です。[補足表](CHAPTER_III_SUPPLEMENT.md)には、式 (120)–(135)、(138)–(171)、(395) と本文5か所に対応する宣言があります。

## 多重調和関数と多重劣調和関数

正則円板に引き戻して多重劣調和性を判定できるのはどのような場合でしょうか。[III.2.88](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=468) の必要性は任意の複素空間で成り立ちます。上半連続な関数について、被約化が多様体なら逆向きも成り立ちます。一般の逆向きは[特異点での局所延長](DISK_CRITERION.ja.md)を仮定します。

[二つの利用例](../Examples/Potentials.lean)では、コンパクトで連結な空間上の関数が円板判定を満たすときに定数となることを示します。多様体の場合と一般の複素空間の場合を比べると、追加の仮定が必要な箇所が分かります。多重劣調和性が既に分かっていれば、III.2.90–91 の最大値原理と定数性には、特異点での円板判定も特異点解消も不要です。

```sh
lake build ANNS.ChapterIII.HolomorphicDiskCriterion ANNS.ChapterIII.ComplexMaximumPrinciple
lake env lean Examples/Potentials.lean
python3 scripts/lookup.py III.2.88 --lean --match disk_criterion_smooth_reduction
python3 scripts/lookup.py 'III.2.(169)' --lean --match formula_169
```

| ANNS | 内容 | 解説と利用例 |
| --- | --- | --- |
| III.2.73–74、式 (169) | 尖点 $y^2=x^3$ の3回の点ブローアップで例外係数 2、3、6 を計算します。イデアル $(x,y^2)$ の主化には2回、その根基には1回の点ブローアップを使います。 | [尖点](CUSP_BLOWUPS.ja.md) · [非被約な点](FAT_POINT_BLOWUPS.ja.md) |
| III.2.75–79、式 (170) | 多重調和関数を局所的に分解します。ℂ* では周期から大域表示の対数係数が一意に決まります。 | [局所表示](PLURIHARMONIC.ja.md) · [大域表示の障害](PLURIHARMONIC_OBSTRUCTION.ja.md) |
| III.2.80–84、式 (171) | アフィン円板による判定と、正の次元で局所可積分な実関数が一意な多重劣調和代表をもつためのカレントの半正値条件を扱います。 | [直線による判定](PLURISUBHARMONIC.ja.md) · [カレント](PLURISUBHARMONIC_CURRENTS.ja.md) |
| III.2.85–86 | 狭義多重劣調和性の摂動による判定と、局所一様上界のある族の上包絡の上半連続正則化を示します。 | [狭義多重劣調和性](STRICT_PLURISUBHARMONIC.ja.md) · [上包絡](UPPER_ENVELOPES.ja.md) |
| III.2.87–89 | 局所延長による定義の埋め込みからの独立性と、共通零点で −∞ を取る対数型の例を扱います。 | [複素空間](SPACE_POTENTIALS.ja.md) · [円板判定](DISK_CRITERION.ja.md) · [対数極](LOGARITHMIC_POLES.ja.md) |
| III.2.90–92 | 最大値原理には被約性も純次元性も不要です。平面三重点では両符号が別々に多重劣調和延長をもっても C¹ 延長をもたない例を構成します。 | [最大値原理](COMPLEX_MAXIMUM.ja.md) · [三重点](TRIPLE_POINT.ja.md) |
| III.2.93–95 | 多様体上で閉多重極集合を越えて多重劣調和関数を延長できる条件は局所上界の存在です。連結多様体では補集合も連結です。 | [多重極集合](PLURIPOLAR.ja.md) · [除去](PLURIPOLAR_REMOVAL.ja.md) |

尖点の[式 (169)](CHAPTER_III_SUPPLEMENT.md) は `III.2.(169)`、Grauert の[固有直像定理](../ANNS/ChapterIII/ProperDirectImage.lean)は `III.2.169` と入力すると区別できます。

## 因子と特異点解消

v0.59.0 で III.2.65–66、68–72 を追加し、III.2.67 の茎と完全列、III.2.57 の勾配不等式に関する証明も拡充しました。[主な宣言の利用例](../Examples/DivisorResolution.lean)があります。二次錐の例だけなら次の最初の2行で確認できます。

```sh
lake build ANNS.ChapterIII.QuadraticCone
lake env lean Examples/QuadraticCone.lean
python3 scripts/lookup.py III.2.68 --lean --match index_two
python3 scripts/lookup.py 'III.2.(168)' --lean --match formula_168
```

| 項目 | 結果と適用範囲 | 利用例 |
| --- | --- | --- |
| III.2.65、式 (165) | 局所方程式の逆数を枠に取って可逆層と標準有理型切断を構成します。多様体上では直線束を復元し、零因子の重複度を確認します。 | [DivisorLines](../Examples/DivisorLines.lean) |
| III.2.66 | 射影直線の一点 `[0:1]` に対応する直線束は普遍直線束の双対です。 | [ProjectivePoint](../Examples/ProjectivePoint.lean) |
| III.2.67 | 非被約空間も含め、有理型関数の茎と全商環を同一視し、単元群の層の短完全列を得ます。 | [CartierExact](../Examples/CartierExact.lean) |
| III.2.68 | 二次錐 `xy = z²` の指定した素因子 `D` について `div(x) = 2D` です。頂点の近傍で `mD` が Cartier 因子から来るのは `m` が偶数のときに限り、その逆も成立します。 | [QuadraticCone](../Examples/QuadraticCone.lean) |
| III.2.69 | 射影結節三次曲線には正規交叉があります。大域的な既約成分が滑らかでないため、単純正規交叉にはなりません。 | [SimpleNormalCrossings](../Examples/SimpleNormalCrossings.lean)・[ProperModifications](../Examples/ProperModifications.lean) |
| III.2.70 | 局所方程式の分子と分母が引き戻しの前後で非零因子となる表示を各点で選べれば、Cartier 因子の引き戻しは一意に存在します。 | [DivisorPullback](../Examples/DivisorPullback.lean) |
| 式 (166)–(167) | 点のブローアップで例外因子の係数を局所方程式の位数から計算します。狭義変換と全変換を区別し、指定された因子群上で押し出しを扱います。 | [PointTransforms](../Examples/PointTransforms.lean)・[StrictTransforms](../Examples/StrictTransforms.lean) |

### 解消の存在を仮定する範囲

- **III.2.71** は[局所主化](ASSUMPTIONS.md#local-principalization)を仮定します。複素多様体の各連結成分で恒等的には零でない連接イデアルに対し、コンパクト集合の近傍で滑らかな閉中心に沿う有限列、拡大イデアルの可逆性と零集合の単純正規交叉性を受け取ります。[式 (168)](../Examples/LogResolutions.lean) は対数解消が与えられたときの有効 Cartier 因子の一意性を含む結論です。
- **III.2.72** は被約複素空間に対する[特異点解消の塔](ASSUMPTIONS.md#desingularization-tower)を仮定します。[固有改変](../Examples/Desingularization.lean)が正則部分の上で同型となり、相対コンパクトな開集合上で列が安定します。特異集合がコンパクトなら有限列で足ります。その逆像を単純正規交叉にする段階では別途主化が必要です。空間自体がコンパクトなら III.2.71 の仮定で足り、特異集合のみがコンパクトな場合には恒等写像との貼り合わせも仮定します。

[補足表](CHAPTER_III_SUPPLEMENT.md)で `III.2.(164)` から `III.2.(168)` は順に勾配不等式、局所枠、例外因子の重複度、押し出し、解消後のイデアルの式です。括弧のない `III.2.164` から `III.2.168` は順に消滅イデアル、岡–Cartan の定理、切断空間の位相、岡の第三連接定理、尖点の正規化を扱います。この五つの番号付き項目のうち今回までの収録は III.2.164 のみです。

## 複素空間、因子と連接層

[定理 III.2.163 岡の第二連接定理](../ANNS/ChapterIII/ComplexSecondCoherence.lean)を使うには、プロジェクトのルートで次を実行します。この例では零点定理、被約化、局所分枝と次元も扱います。

```sh
lake exe cache get
lake build ANNS.ChapterIII.LocalGeometry
lake env lean Examples/LocalGeometry.lean
```

別の項目を試すには、2か所の `LocalGeometry` を表の「利用例」欄の名前に置き換えます。番号のリンク先で仮定を確認できます。

| 対応と仮定 | 内容 | 利用例 |
| --- | --- | --- |
| [III.2.27–32](COMPLEX_SPACES.ja.md) | 解析的部分集合、閉部分空間と二重点 | [ComplexSpaces](../Examples/ComplexSpaces.lean) |
| [III.2.33–36](HOLOMORPHIC_MAPS.ja.md) | 正則写像の局所持ち上げと構造層の連接性 | [HolomorphicMaps](../Examples/HolomorphicMaps.lean) |
| [III.2.37–41、163–164](LOCAL_GEOMETRY.ja.md) | 零点定理、被約化、局所分枝と岡の第二連接定理 | [LocalGeometry](../Examples/LocalGeometry.lean) |
| [III.2.42–43](FINITE_PROJECTIONS.ja.md) | 有限分岐被覆と局所パラメータ表示 | [FiniteProjections](../Examples/FiniteProjections.lean) |
| [III.2.44–46、48](GLOBAL_GEOMETRY.ja.md) | 正則部分、大域既約成分と局所次元の上半連続性 | [GlobalGeometry](../Examples/GlobalGeometry.lean) |
| [III.2.47、49–51](CURVES_CODIMENSION.ja.md) | 節点三次曲線、次元の異なる成分と余次元 | [CurvesAndCodimension](../Examples/CurvesAndCodimension.lean) |
| [III.2.52–54、169](SINGULAR_FINITE.ja.md) | 特異点集合、有限写像と Grauert の固有直像定理 | [SingularAndFinite](../Examples/SingularAndFinite.lean) |
| [III.2.55–57](REAL_ANALYTIC_TOOLS.ja.md) | 仮定を明示した三角形分割と勾配不等式 | [RealAnalyticTools](../Examples/RealAnalyticTools.lean) |
| [III.2.58](BUNDLES_ON_SPACES.ja.md) | 被約複素空間の正則ベクトル束と局所自由層 | [BundlesOnSpaces](../Examples/BundlesOnSpaces.lean) |
| [III.2.59–60](DIVISORS_EQUATIONS.ja.md) | Weil 因子と超曲面の局所方程式 | [DivisorsAndEquations](../Examples/DivisorsAndEquations.lean) |
| [III.2.61–62](ORDERS_OF_VANISHING.ja.md) | 点と超曲面に沿う消滅次数 | [OrdersOfVanishing](../Examples/OrdersOfVanishing.lean) |
| [III.2.63](WEIGHTED_INTEGRABILITY.ja.md) | 対数型の重みに関する局所二乗可積分性 | [WeightedIntegrability](../Examples/WeightedIntegrability.lean) |
| [III.2.64、67](PRINCIPAL_DIVISORS.ja.md) | 有理型関数、主因子と Cartier 因子 | [PrincipalDivisors](../Examples/PrincipalDivisors.lean) |
| [III.2.64](PLANE_DIVISORS.ja.md) | 平面上の単項式とカスプの主因子 | [PlaneDivisors](../Examples/PlaneDivisors.lean) |

### ANNS の定義で岡と Grauert の定理を使う

- [III.2.163](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=525) は、非被約空間を含む複素空間上で、解析的部分集合の全消滅イデアル層の連接性を与えます。`common_generators` では一つの近傍と有限個の切断を選び、その近傍内の全点で茎を生成できます。III.2.164 では、閉部分空間のイデアルを短完全列で周囲のイデアルと比較します。
- [III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean) は II.3.99 の直像関手を使います。固有正則写像と連接層が与えられると、`theorem_2_169` は次数零を含む全次数の高次直像の連接性を与えます。通常の直像には `coherent_direct` を使います。始域と終域は非被約でも構いません。III.2.54 は次数零の場合を使い、有限写像のもとで局所次元を比較します。
- どちらも [III.2.29 の複素空間](COMPLEX_SPACES.ja.md)を用い、Hausdorff 性と第二可算性を仮定します。局所方程式を用いて第二可算性を外した Grauert の定理は [Oka の案内](OKA.ja.md)にあります。

### 利用時に確かめる仮定

- [III.2.55](REAL_ANALYTIC_TOOLS.ja.md) では実解析的な三角形分割の存在を仮定します。III.2.56 の `remark_2_56` は与えられた分割からの帰結です。解析的部分集合に適用する `analytic_pair` と `compact_homology` は III.2.55 と同じ存在仮定を使います。
- [III.2.57 と式 (164)](REAL_ANALYTIC_TOOLS.ja.md) の勾配不等式には、正則関数の芽一つに対する局所主化を仮定します。非臨界点の場合と実次元が1以下の場合はこの仮定を使わずに証明できます。 [III.2.71 の局所主化の仮定からの導出](../Examples/GradientFromResolution.lean)では、正則関数の芽に対する解消を別に与える必要はありません。
- [III.2.67](PRINCIPAL_DIVISORS.ja.md) の Cartier 因子と Weil 因子の群同型は**複素多様体上**で示しています。局所分数の構成は特異空間や非被約空間でも使えます。

## §2.1–2.3　複素多様体、正則ベクトル束と Chern 曲率

たとえば III.2.22 で曲率と第一 Chern 類の関係を調べるには、プロジェクトのルートで次を実行します。

```sh
lake exe cache get
lake build ANNS.ChapterIII.ChernComparison
lake env lean Examples/ChernComparison.lean
```

別の項目を試すには、2か所の `ChernComparison` を表の「利用例」欄の名前に置き換えます。番号のリンク先に仮定や使い方をまとめました。

| 対応と仮定 | 内容 | 利用例 |
| --- | --- | --- |
| [III.2.1–5](COMPLEX_MANIFOLDS.ja.md) | アトラス、局所環付き空間と構造層の連接性 | [ComplexManifolds](../Examples/ComplexManifolds.lean) |
| [III.2.6](HERMITIAN_MANIFOLDS.ja.md) | Hermite 計量、基本形式と正規座標 | [HermitianManifolds](../Examples/HermitianManifolds.lean) |
| [III.2.7–8](SUBMANIFOLDS.ja.md) | 部分多様体の消滅イデアルと構造層 | [Submanifolds](../Examples/Submanifolds.lean) |
| [III.2.9–10](IMMERSIONS.ja.md) | 正則はめ込み、固有埋め込みと Levi 葉 | [Immersions](../Examples/Immersions.lean) |
| [III.2.11–12](HOLOMORPHIC_BUNDLES.ja.md) | 正則ベクトル束と局所自由層の対応 | [HolomorphicBundles](../Examples/HolomorphicBundles.lean) |
| [III.2.13–14、16](BUNDLE_MORPHISMS.ja.md) | 階数の跳びと層の核・像・余核 | [BundleMorphisms](../Examples/BundleMorphisms.lean) |
| [III.2.14–15](BUNDLE_OPERATIONS.ja.md) | 束の演算、Picard 群と原点のブローアップ | [BundleOperations](../Examples/BundleOperations.lean) |
| [III.2.15](POINT_BLOWUPS.ja.md) | 一般の複素多様体の一点ブローアップ | [PointBlowups](../Examples/PointBlowups.lean) |
| [III.2.17](VALUED_FORMS.ja.md) | 束値形式の Dolbeault 作用素 | [ValuedForms](../Examples/ValuedForms.lean) |
| [III.2.18](SHEAF_NOTATION.ja.md) | 点の極大イデアル、捻りとカレント | [SheafNotation](../Examples/SheafNotation.lean) |
| [III.2.19](BUNDLE_CONNECTIONS.ja.md) | 切断上の接続から束値形式への延長 | [BundleConnections](../Examples/BundleConnections.lean) |
| [III.2.20](CHERN_CONNECTIONS.ja.md) | Chern 接続の存在と一意性 | [ChernConnections](../Examples/ChernConnections.lean) |
| [III.2.21](LINE_CURVATURE.ja.md) | 局所重みと曲率類の計量独立性 | [LineCurvatureForms](../Examples/LineCurvatureForms.lean) |
| [III.2.22](CHERN_COMPARISON.ja.md) | 第一 Chern 類と実 de Rham コホモロジー | [ChernComparison](../Examples/ChernComparison.lean) |
| [III.2.23–24](SURFACE_METRICS.ja.md) | 射影直線・複素平面・単位円板の接束計量 | [SurfaceMetrics](../Examples/SurfaceMetrics.lean) |
| [III.2.25–26](PROJECTIVE_DEGREES.ja.md) | 整数次数と Fubini–Study 計量 | [ProjectiveDegrees](../Examples/ProjectiveDegrees.lean) |

III.2.12 では正則切断の層をとる操作が、同じ階数の正則ベクトル束と局所自由層の同型類の間に全単射を与えます。III.2.13 の複素直線上で座標関数を掛ける例では、原点でファイバー上の写像は零写像になる一方、層の射の核は零層です。

III.2.22 は、Hausdorff かつパラコンパクトな複素多様体上の正則直線束について、II.3.86 の第一 Chern 類を実係数に移したものと $(i/2\pi)\Theta_h$ の類を比較します。III.2.25 では、射影直線上で曲率の積分と遷移関数の巻き数から同じ整数次数が得られます。III.2.26 の商計量の曲率を付録の式 (395) から探すには、次の3行目を使います。

```sh
python3 scripts/lookup.py III.2.22 --lean --match proposition_2_22
python3 scripts/lookup.py III.2.25 --lean --match degree_tangent
python3 scripts/lookup.py 'III.2.(395)' --lean --match formula_395
```

## §1　複素 Euclid 空間の領域上の複素解析

| 内容 | 対応と仮定 | Lean での利用例 |
| --- | --- | --- |
| 双次数、正値性、正規座標と体積 | [III.1.1–10、25](POSITIVE_FORMS.ja.md) | [PositiveForms](../Examples/PositiveForms.lean) |
| 正カレントと測度、p = 1 と p = n | [III.1.5–6](ENDPOINT_CURRENTS.ja.md) | [EndpointCurrents](../Examples/EndpointCurrents.lean) |
| 複素 Hessian、定義関数と Levi 形式 | [III.1.11–17](LEVI_FORMS.ja.md) | [LeviForms](../Examples/LeviForms.lean) |
| Hartogs の定理、弱解と級数表示 | [III.1.18–23](HARTOGS.ja.md) | [SeparateAnalyticity](../Examples/SeparateAnalyticity.lean) |
| Cauchy 評価、Montel の定理、局所流と逆写像 | [式 (120)–(124) と本文](SEVERAL_VARIABLES.ja.md) | [SeveralVariables](../Examples/SeveralVariables.lean) |
| 引き戻しと座標不変性 | [式 (125)–(128)](COORDINATE_INVARIANCE.ja.md) | [CoordinateInvariance](../Examples/CoordinateInvariance.lean) |
| 球面上のノルム、完備化、固定領域での評価 | [III.1.24、27、28 と式 (113)–(119)](SELECTED_VARIABLES.ja.md) | [SelectedVariables](../Examples/SelectedVariables.lean) |
| Weierstrass の除法・準備定理、Noether 性、一意分解性 | [III.1.26、28–34 と局所代数](LOCAL_ALGEBRA.ja.md) | [LocalAlgebra](../Examples/LocalAlgebra.lean) |
| 関係層、近傍上の共通生成元、岡の第一連接定理 | [III.1.35–41 と Oka の定義の比較](COHERENCE.ja.md) | [FirstCoherence](../Examples/FirstCoherence.lean) |
| 消滅イデアル、行列の核、多項式関係、強 Noether 性 | [III.1.38–45 の証明の依存関係](../Verification/CoherentSheavesAudit.lean) | [CoherentSheaves](../Examples/CoherentSheaves.lean) |

初回はプロジェクトのルートで `lake exe cache get` を実行します。必要な結果だけ試す場合は、次の表から一組を選べます。

| 対象 | 部分ビルド | 利用例の検査 |
| --- | --- | --- |
| III.1.1–10, 25 | `lake build ANNS.ChapterIII.PositiveForms` | `lake env lean Examples/PositiveForms.lean` |
| III.1.5–6 | `lake build ANNS.ChapterIII.EndpointCurrents` | `lake env lean Examples/EndpointCurrents.lean` |
| III.1.11–17 | `lake build ANNS.ChapterIII.LeviForms` | `lake env lean Examples/LeviForms.lean` |
| III.1.18–23 | `lake build ANNS.ChapterIII.SeparateAnalyticity` | `lake env lean Examples/SeparateAnalyticity.lean` |
| (120)–(124) | `lake build ANNS.ChapterIII.SeveralVariables` | `lake env lean Examples/SeveralVariables.lean` |
| (125)–(128) | `lake build ANNS.ChapterIII.CoordinateInvariance` | `lake env lean Examples/CoordinateInvariance.lean` |
| III.1.41 | `lake build ANNS.ChapterIII.OkaFirst` | `lake env lean Examples/FirstCoherence.lean` |
| III.1.28–34 | `lake build ANNS.ChapterIII.LocalAlgebra` | `lake env lean Examples/LocalAlgebra.lean` |
| III.1.24, 27 | `lake build ANNS.ChapterIII.SelectedVariables` | `lake env lean Examples/SelectedVariables.lean` |

## 同じ番号に複数の結果がある場合

III.1.18 では、局所二乗可積分な弱解から得られる正則代表元と、連続性を仮定して元の関数自身の正則性を示す場合を区別します。III.1.19 の一意性は開集合の各点での一致です。[III.1.41 への応用](../ANNS/ChapterIII/HartogsRelations.lean)もあります。

```sh
python3 scripts/lookup.py III.1.18 --lean --limit 2
python3 scripts/lookup.py III.1.19 --lean --match weak_iff_analytic_representative
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 1
python3 scripts/lookup.py III.1.P365 --lean --match compactAlgebra_complete
```

たとえば III.1.28 では、正則関数の芽に対する除法と、固定した円柱上での商のノルム評価を別々に取り出せます。後者では除数を正規化し、摂動の大きさに条件を置きます。次のコマンドはそれぞれの `import` と `#check` を出力します。

```sh
python3 scripts/lookup.py III.1.28 --lean --match theorem_1_28
python3 scripts/lookup.py III.1.28 --lean --match division_on_cylinder
```

## 岡の定理を利用する箇所

[定義 III.1.36](../ANNS/ChapterIII/CoherentDefinition.lean) では、近傍内のすべての茎を同じ有限組で生成する条件を、有限型と有限自由層からの射の核を使った条件と比較します。[定理 III.1.41](../ANNS/ChapterIII/OkaFirst.lean) はこの同値を介して [Oka の定理](../Oka/FirstCoherence.lean) を適用します。[依存関係の検査](../Verification/FirstCoherenceAudit.lean)では、同値の証明に岡の定理が入らず、III.1.41 の証明には実際に使われることを確認します。III.1.37 は式 (135) と茎での生成など数学的内容を対象にしています。

[III.1.44](../ANNS/ChapterIII/StrongNoetherian.lean) は Oka の有向族に対する停留定理を適用します。コンパクト集合全体に対して、共通の近傍と添字が得られます。III.1.45 では、大域切断の族から、各相対コンパクトな開集合で十分な有限部分族を選べます。

## 収録したソース

[Oka 0.1135.0 の全4,276モジュール](OKA.ja.md)を独立した名前空間で収めています。第III章はこのうち56本を直接 import します。依存先を含む984本のソースは Oka 0.64.0 と一致します。[出典記録](CHAPTER_III_SOURCES.json)で直接の import と各ファイルのハッシュを確認できます。III.2.8 の消滅イデアルの計算には、[座標部分空間](../Oka/CoordinateKernel.lean)と[局所的な一次結合](../Oka/NullDivision.lean)に関する補題を使います。[上田理論からの移植記録](OKA_PORTING.ja.md)と[検証記録](VERIFICATION.md)も参照してください。
