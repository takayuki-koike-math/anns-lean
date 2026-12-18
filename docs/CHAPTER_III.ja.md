# 第III章　複素解析と複素幾何

[English](CHAPTER_III.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [全体の使い方](../README.ja.md)

[番号別早見表](CHAPTER_III_LOOKUP.md)には、ANNS v1.2 の [§1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=351) の45項目と [§2.1–2.3](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=414) の26項目、計 **71項目** を収録しています。[補足表](CHAPTER_III_SUPPLEMENT.md)には、式 (120)–(128)、(138)–(153)、(395) と本文5か所に対応する宣言があります。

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

第III章が使用する Oka 0.64.0 の917本をそのまま含む [Oka 0.640.0 の全モジュール](OKA.ja.md)を独立した名前空間で収めています。[出典記録](CHAPTER_III_SOURCES.json)に直接の import と917ファイルのハッシュを掲載しました。III.2.8 の消滅イデアルの計算には、[座標部分空間](../Oka/CoordinateKernel.lean)と[局所的な一次結合](../Oka/NullDivision.lean)に関する補題を使います。[上田理論からの移植記録](OKA_PORTING.ja.md)と[検証記録](VERIFICATION.md)も参照してください。
