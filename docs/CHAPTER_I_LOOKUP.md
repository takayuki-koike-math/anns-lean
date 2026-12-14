# Chapter I　番号別早見表

番号から証明の範囲へ、宣言名から Lean の該当行へ移動できます。列の数字は印刷ページです。
演習には Appendix の解答開始ページを載せています。定義・記号には「定義」を付けました。
各行に一つの宣言を示しています。関連する主要な宣言は `python3 scripts/lookup.py I.7.37 --lean` のように検索できます。

[使い方と適用範囲](CHAPTER_I.md) ・ [全章の索引](THEOREM_INDEX.md)

[English](CHAPTER_I_LOOKUP.en.md)

## §1

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.1.1](THEOREM_INDEX.md#i-1-1) | 代数学の基本定理 | 1 | — | [`ANNS.ChapterI.theorem_1_1_exists_root`](../ANNS/ChapterI/Polynomials.lean#L23) |
| [I.1.2](THEOREM_INDEX.md#i-1-2) | 多項式の根の Cauchy 評価 | 2 | — | [`ANNS.ChapterI.lemma_1_2`](../ANNS/ChapterI/Polynomials.lean#L34) |
| [I.1.3](THEOREM_INDEX.md#i-1-3) | 重複度を含む根の連続性 | 2 | — | [`ANNS.ChapterI.lemma_1_3`](../ANNS/ChapterI/RootContinuity.lean#L204) |
| [I.1.4](THEOREM_INDEX.md#i-1-4) | Liouville の近似定理 | 3 | — | [`ANNS.ChapterI.theorem_1_4`](../ANNS/ChapterI/Polynomials.lean#L52) |
| [I.1.5](THEOREM_INDEX.md#i-1-5) | Gauss の補題と有理根 | 4 | — | [`ANNS.ChapterI.lemma_1_5`](../ANNS/ChapterI/Polynomials.lean#L68) |
| [I.1.6](THEOREM_INDEX.md#i-1-6) | 定義　Diophantine 条件と代数的無理数 | 5 | — | [`ANNS.ChapterI.Diophantine.irrational`](../ANNS/ChapterI/Diophantine.lean#L22) |
| [I.1.7](THEOREM_INDEX.md#i-1-7) | Diophantine 条件を満たさない無理数 | 5 | 788 | [`ANNS.ChapterI.liouville_uncountable`](../ANNS/ChapterI/LiouvilleNumbers.lean#L58) |

## §2

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.2.1](THEOREM_INDEX.md#i-2-1) | 半正定値行列の零対角成分 | 7 | 789 | [`ANNS.ChapterI.mini_exercise_2_1`](../ANNS/ChapterI/HermitianMatrices.lean#L35) |
| [I.2.2](THEOREM_INDEX.md#i-2-2) | 正定値 Hermitian 行列の正の平方根 | 7 | 789 | [`ANNS.ChapterI.mini_exercise_2_2`](../ANNS/ChapterI/HermitianMatrices.lean#L47) |
| [I.2.3](THEOREM_INDEX.md#i-2-3) | 定義　Hermitian 内積の線形な変数 | 8 | — | [`ANNS.Conventions.bracket`](../ANNS/ChapterI/BracketConvention.lean#L22) |
| [I.2.4](THEOREM_INDEX.md#i-2-4) | 直交補空間での負定値性と等号条件 | 8 | — | [`ANNS.ChapterI.lemma_2_4`](../ANNS/ChapterI/HermitianSignature.lean#L250) |

## §3

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.3.1](THEOREM_INDEX.md#i-3-1) | コンパクト空間からの閉写像 | 9 | 789 | [`ANNS.ChapterI.mini_exercise_3_1`](../ANNS/ChapterI/Topology.lean#L17) |
| [I.3.2](THEOREM_INDEX.md#i-3-2) | コンパクト因子と直積の射影 | 9 | 789 | [`ANNS.ChapterI.mini_exercise_3_2`](../ANNS/ChapterI/Topology.lean#L22) |
| [I.3.3](THEOREM_INDEX.md#i-3-3) | Hermitian 行列族の正定値性の安定性 | 9 | 790 | [`ANNS.ChapterI.eventually_posDef`](../ANNS/ChapterI/MatrixContinuity.lean#L43) |
| [I.3.4](THEOREM_INDEX.md#i-3-4) | 定義　距離と Hermitian 内積 | 9 | — | [`ANNS.Conventions.distance_from_metric`](../ANNS/ChapterI/DistanceConvention.lean#L21) |
| [I.3.5](THEOREM_INDEX.md#i-3-5) | 有界性と全有界性 | 10 | 791 | [`ANNS.ChapterI.mini_exercise_3_5_counterexample`](../ANNS/ChapterI/MetricExercises.lean#L85) |
| [I.3.6](THEOREM_INDEX.md#i-3-6) | コンパクト性と列コンパクト性 | 10 | 792 | [`ANNS.ChapterI.mini_exercise_3_6_i`](../ANNS/ChapterI/MetricExercises.lean#L100) |
| [I.3.7](THEOREM_INDEX.md#i-3-7) | コンパクト部分集合の Hausdorff 距離 | 10 | 792 | [`ANNS.ChapterI.mini_exercise_3_7_i`](../ANNS/ChapterI/HausdorffCompacts.lean#L133) |
| [I.3.8](THEOREM_INDEX.md#i-3-8) | Banach の不動点定理 | 11 | — | [`ANNS.ChapterI.theorem_3_8`](../ANNS/ChapterI/Topology.lean#L28) |
| [I.3.9](THEOREM_INDEX.md#i-3-9) | 縮小写像の反復と収束 | 11 | 796 | [`ANNS.ChapterI.mini_exercise_3_9`](../ANNS/ChapterI/Topology.lean#L38) |
| [I.3.10](THEOREM_INDEX.md#i-3-10) | 有限開被覆の縮小と重なりの閉包 | 11 | 797 | [`ANNS.ChapterI.mini_exercise_3_10_i`](../ANNS/ChapterI/ShrinkingCovers.lean#L75) |
| [I.3.11](THEOREM_INDEX.md#i-3-11) | パラメータ付き最大値・最小値の半連続性 | 12 | 799 | [`ANNS.ChapterI.mini_exercise_3_11_i_lower`](../ANNS/ChapterI/Semicontinuity.lean#L81) |
| [I.3.12](THEOREM_INDEX.md#i-3-12) | パラコンパクト Hausdorff 空間の正規性 | 12 | — | [`ANNS.ChapterI.lemma_3_12`](../ANNS/ChapterI/Topology.lean#L55) |
| [I.3.13](THEOREM_INDEX.md#i-3-13) | 局所有限和と閉包 | 13 | — | [`ANNS.ChapterI.lemma_3_13`](../ANNS/ChapterI/Topology.lean#L59) |
| [I.3.14](THEOREM_INDEX.md#i-3-14) | 連続関数による分離と 1 の分割 | 14 | 800 | [`ANNS.ChapterI.mini_exercise_3_14_i`](../ANNS/ChapterI/Partitions.lean#L21) |
| [I.3.15](THEOREM_INDEX.md#i-3-15) | 閉写像とコンパクトな逆像 | 14 | — | [`ANNS.ChapterI.lemma_3_15`](../ANNS/ChapterI/Topology.lean#L65) |
| [I.3.16](THEOREM_INDEX.md#i-3-16) | 固有写像と閉写像 | 15 | 801 | [`ANNS.ChapterI.mini_exercise_3_16_i`](../ANNS/ChapterI/Topology.lean#L77) |
| [I.3.17](THEOREM_INDEX.md#i-3-17) | 開写像のコンパクトなファイバーと局所固有性 | 15 | — | [`ANNS.ChapterI.lemma_3_17`](../ANNS/ChapterI/LocalProperness.lean#L16) |

## §4

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.4.1](THEOREM_INDEX.md#i-4-1) | 各変数の滑らかさと同時連続性 | 16 | 801 | [`ANNS.ChapterI.mini_exercise_4_1`](../ANNS/ChapterI/BasicCalculus.lean#L75) |
| [I.4.2](THEOREM_INDEX.md#i-4-2) | べき関数の端点での可積分性 | 17 | — | [`ANNS.ChapterI.lemma_4_2`](../ANNS/ChapterI/BasicCalculus.lean#L83) |
| [I.4.3](THEOREM_INDEX.md#i-4-3) | べき関数の広義積分 | 17 | 802 | [`ANNS.ChapterI.mini_exercise_4_3`](../ANNS/ChapterI/BasicCalculus.lean#L88) |
| [I.4.4](THEOREM_INDEX.md#i-4-4) | 非負性と展開係数 | 17 | 802 | [`ANNS.ChapterI.mini_exercise_4_4_i`](../ANNS/ChapterI/NonnegativeExpansion.lean#L232) |
| [I.4.5](THEOREM_INDEX.md#i-4-5) | 陰関数定理 | 17 | 803 | [`ANNS.ChapterI.mini_exercise_4_5`](../ANNS/ChapterI/ImplicitFunction.lean#L53) |
| [I.4.6](THEOREM_INDEX.md#i-4-6) | 四次関数と狭義凸性 | 17 | — | [`ANNS.ChapterI.remark_4_6`](../ANNS/ChapterI/ConvexExamples.lean#L182) |
| [I.4.7](THEOREM_INDEX.md#i-4-7) | Hessian による凸性の判定 | 18 | — | [`ANNS.ChapterI.proposition_4_7_i`](../ANNS/ChapterI/HessianConvexity.lean#L291) |
| [I.4.8](THEOREM_INDEX.md#i-4-8) | 滑らかな単調凸関数の例 | 18 | — | [`ANNS.ChapterI.example_4_8_i`](../ANNS/ChapterI/ConvexExamples.lean#L197) |
| [I.4.9](THEOREM_INDEX.md#i-4-9) | 最大値の正則化 | 19 | — | [`ANNS.ChapterI.example_4_9`](../ANNS/ChapterI/RegularizedMax.lean#L287) |
| [I.4.10](THEOREM_INDEX.md#i-4-10) | 指数和の対数と凸性 | 19 | 805 | [`ANNS.ChapterI.mini_exercise_4_10_i`](../ANNS/ChapterI/LogSumExp.lean#L126) |
| [I.4.11](THEOREM_INDEX.md#i-4-11) | 滑らかな凸優関数 | 19 | 807 | [`ANNS.ChapterI.mini_exercise_4_11_i`](../ANNS/ChapterI/ConvexMajorants.lean#L168) |
| [I.4.12](THEOREM_INDEX.md#i-4-12) | Picard–Lindelöf の存在と一意性 | 19 | — | [`ANNS.ChapterI.theorem_4_12`](../ANNS/ChapterI/OrdinaryDifferentialEquations.lean#L122) |
| [I.4.13](THEOREM_INDEX.md#i-4-13) | Lipschitz 曲線の空間の完備性 | 20 | 810 | [`ANNS.ChapterI.miniExercise_4_13`](../ANNS/ChapterI/PicardOperator.lean#L165) |
| [I.4.14](THEOREM_INDEX.md#i-4-14) | Picard 積分作用素の縮小性 | 21 | 811 | [`ANNS.ChapterI.miniExercise_4_14`](../ANNS/ChapterI/PicardOperator.lean#L169) |
| [I.4.15](THEOREM_INDEX.md#i-4-15) | 対数特異点をもつ常微分方程式 | 21 | 812 | [`ANNS.ChapterI.miniExercise_4_15`](../ANNS/ChapterI/RegularSingularODE.lean#L291) |
| [I.4.16](THEOREM_INDEX.md#i-4-16) | 定義　局所フローの定義 | 21 | — | [`ANNS.LocalFlows.IsLocalFlow`](../ANNS/ChapterI/LocalFlows.lean#L34) |
| [I.4.17](THEOREM_INDEX.md#i-4-17) | 初期値への依存性と局所フロー | 22 | — | [`ANNS.ChapterI.theorem_4_17`](../ANNS/ChapterI/FlowRegularity.lean#L44) |
| [I.4.18](THEOREM_INDEX.md#i-4-18) | 一様な時間区間での局所フローの構成 | 22 | 813 | [`ANNS.ChapterI.miniExercise_4_18`](../ANNS/ChapterI/FlowRegularity.lean#L82) |
| [I.4.19](THEOREM_INDEX.md#i-4-19) | 滑らかな局所フローの群法則 | 22 | — | [`ANNS.ChapterI.corollary_4_19`](../ANNS/ChapterI/FlowRegularity.lean#L58) |
| [I.4.20](THEOREM_INDEX.md#i-4-20) | 平面の回転フロー | 22 | 814 | [`ANNS.ChapterI.miniExercise_4_20`](../ANNS/ChapterI/RotationFlow.lean#L65) |

## §5

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.5.1](THEOREM_INDEX.md#i-5-1) | 素イデアル・極大イデアル・根基 | 23 | 814 | [`ANNS.ChapterI.miniExercise_5_1_four_not_prime`](../ANNS/ChapterI/AlgebraBasics.lean#L55) |
| [I.5.2](THEOREM_INDEX.md#i-5-2) | Noether 環と一意分解 | 23 | 815 | [`ANNS.ChapterI.miniExercise_5_2_domain`](../ANNS/ChapterI/AlgebraBasics.lean#L66) |
| [I.5.3](THEOREM_INDEX.md#i-5-3) | 局所化と分数体 | 23 | 815 | [`ANNS.ChapterI.miniExercise_5_3`](../ANNS/ChapterI/Localization.lean#L23) |
| [I.5.4](THEOREM_INDEX.md#i-5-4) | 有限生成加群と部分加群 | 24 | 815 | [`ANNS.ChapterI.InfinitePolynomial.variableIdeal_not_fg`](../ANNS/ChapterI/NonNoetherianPolynomial.lean#L41) |
| [I.5.5](THEOREM_INDEX.md#i-5-5) | Tor₁ とねじれ部分加群 | 26 | 816 | [`ANNS.ChapterI.miniExercise_5_5`](../ANNS/ChapterI/PrincipalTor.lean#L95) |
| [I.5.6](THEOREM_INDEX.md#i-5-6) | 有限生成アーベル群 | 28 | 816 | [`ANNS.ChapterI.miniExercise_5_6`](../ANNS/ChapterI/FinitelyGeneratedExt.lean#L57) |
| [I.5.7](THEOREM_INDEX.md#i-5-7) | 双対複体のホモロジーと自然写像 | 29 | — | [`ANNS.ChapterI.lemma_5_7_i`](../ANNS/ChapterI/DualHomologyExt.lean#L29) |
| [I.5.8](THEOREM_INDEX.md#i-5-8) | 環への双対と障害 | 30 | — | [`ANNS.ChapterI.corollary_5_8_i`](../ANNS/ChapterI/DualHomologyExt.lean#L55) |
| [I.5.9](THEOREM_INDEX.md#i-5-9) | 体上の双対とホモロジーの同型 | 31 | — | [`ANNS.ChapterI.corollary_5_9`](../ANNS/ChapterI/DualHomologyField.lean#L76) |
| [I.5.10](THEOREM_INDEX.md#i-5-10) | Noether の線形正規化 | 32 | — | [`ANNS.ChapterI.theorem_5_10`](../ANNS/ChapterI/Normalization.lean#L21) |
| [I.5.11](THEOREM_INDEX.md#i-5-11) | 一変数多項式環の完備化 | 32 | 817 | [`ANNS.ChapterI.miniExercise_5_11`](../ANNS/ChapterI/PowerSeriesCompletion.lean#L62) |
| [I.5.12](THEOREM_INDEX.md#i-5-12) | Rees 環と Rees 加群 | 33 | — | [`ANNS.ChapterI.example_5_12_module`](../ANNS/ChapterI/ReesModules.lean#L105) |
| [I.5.13](THEOREM_INDEX.md#i-5-13) | 随伴次数環と随伴次数加群 | 33 | — | [`ANNS.ChapterI.example_5_13_module`](../ANNS/ChapterI/AssociatedGrading.lean#L97) |
| [I.5.14](THEOREM_INDEX.md#i-5-14) | Artin–Rees の定理 | 33 | — | [`ANNS.ChapterI.proposition_5_14`](../ANNS/ChapterI/CommutativeAlgebra.lean#L15) |
| [I.5.15](THEOREM_INDEX.md#i-5-15) | Krull の共通部分定理 | 34 | — | [`ANNS.ChapterI.theorem_5_15`](../ANNS/ChapterI/CommutativeAlgebra.lean#L20) |
| [I.5.16](THEOREM_INDEX.md#i-5-16) | Hilbert–Serre の有理式表示 | 36 | — | [`ANNS.ChapterI.theorem_5_16`](../ANNS/ChapterI/HilbertRational.lean#L72) |
| [I.5.17](THEOREM_INDEX.md#i-5-17) | Hilbert 関数と次元 | 36 | — | [`ANNS.ChapterI.corollary_5_17`](../ANNS/ChapterI/HilbertPolynomial.lean#L46) |
| [I.5.18](THEOREM_INDEX.md#i-5-18) | 多変数形式冪級数環の次元と Hilbert 級数 | 38 | — | [`ANNS.ChapterI.example_5_18_dimension`](../ANNS/ChapterI/FormalPowerSeriesDimension.lean#L64) |
| [I.5.19](THEOREM_INDEX.md#i-5-19) | 正則元による剰余環と次元 | 38 | — | [`ANNS.ChapterI.theorem_5_19`](../ANNS/ChapterI/PrimeCodimension.lean#L104) |

## §6

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.6.1](THEOREM_INDEX.md#i-6-1) | 位相ベクトル空間の基本操作 | 40 | 817 | [`ANNS.ChapterI.mini_6_1_i`](../ANNS/ChapterI/TopologicalVectorSpaces.lean#L44) |
| [I.6.2](THEOREM_INDEX.md#i-6-2) | 原点の近傍・閉包・分離性 | 40 | — | [`ANNS.ChapterI.hausdorffization_isHausdorff`](../ANNS/ChapterI/TopologicalVectorSpaces.lean#L122) |
| [I.6.3](THEOREM_INDEX.md#i-6-3) | Cauchy フィルター基と完備性 | 41 | 819 | [`ANNS.ChapterI.mini_6_3`](../ANNS/ChapterI/TVSCompleteness.lean#L99) |
| [I.6.4](THEOREM_INDEX.md#i-6-4) | 有限次元空間の座標と位相 | 42 | — | [`ANNS.ChapterI.theorem_6_4_i`](../ANNS/ChapterI/FunctionalAnalysis.lean#L22) |
| [I.6.5](THEOREM_INDEX.md#i-6-5) | 密着位相の例 | 43 | — | [`ANNS.ChapterI.remark_6_5`](../ANNS/ChapterI/TVSComplements.lean#L23) |
| [I.6.6](THEOREM_INDEX.md#i-6-6) | 有限次元部分空間と局所コンパクト性 | 43 | 820 | [`ANNS.ChapterI.mini_6_6_i`](../ANNS/ChapterI/TVSSubspaces.lean#L70) |
| [I.6.7](THEOREM_INDEX.md#i-6-7) | 位相的直和と射影 | 43 | — | [`ANNS.Uncomplemented.banach_example`](../ANNS/ChapterI/FourierComplement.lean#L90) |
| [I.6.8](THEOREM_INDEX.md#i-6-8) | 連続双対と有限次元補空間 | 44 | 822 | [`ANNS.ChapterI.mini_6_8`](../ANNS/ChapterI/TVSComplements.lean#L69) |
| [I.6.9](THEOREM_INDEX.md#i-6-9) | 定義　連続双対のノルム位相と弱スター位相 | 44 | — | [`ANNS.ChapterI.banachAlaoglu_6_9`](../ANNS/ChapterI/ContinuousDual.lean#L131) |
| [I.6.10](THEOREM_INDEX.md#i-6-10) | 転置作用素・双対ノルム・二重双対 | 46 | 822 | [`ANNS.ChapterI.mini_6_10_i`](../ANNS/ChapterI/ContinuousDual.lean#L136) |
| [I.6.11](THEOREM_INDEX.md#i-6-11) | Banach 空間の閉値域定理 | 46 | — | [`ANNS.ChapterI.theorem_6_11_annihilators`](../ANNS/ChapterI/ClosedRange.lean#L262) |
| [I.6.12](THEOREM_INDEX.md#i-6-12) | コンパクト作用素の Schauder の定理 | 47 | — | [`ANNS.ChapterI.theorem_6_12`](../ANNS/ChapterI/CompactTranspose.lean#L129) |
| [I.6.13](THEOREM_INDEX.md#i-6-13) | Hilbert 直和・直交射影・Riesz 表現 | 48 | — | [`ANNS.ChapterI.hilbert_6_13_decomposition`](../ANNS/ChapterI/HilbertBasics.lean#L48) |
| [I.6.14](THEOREM_INDEX.md#i-6-14) | 直交補空間と零化空間 | 48 | — | [`ANNS.ChapterI.remark_6_14`](../ANNS/ChapterI/HilbertBasics.lean#L74) |
| [I.6.15](THEOREM_INDEX.md#i-6-15) | 定義　作用素の定義域・グラフ・閉包 | 49 | — | [`ANNS.ChapterI.definition_6_15_graph`](../ANNS/ChapterI/UnboundedOperators.lean#L96) |
| [I.6.16](THEOREM_INDEX.md#i-6-16) | 可閉性と連続延長 | 50 | 824 | [`ANNS.ChapterI.mini_6_16_i`](../ANNS/ChapterI/UnboundedOperators.lean#L100) |
| [I.6.17](THEOREM_INDEX.md#i-6-17) | 定義　非有界作用素の随伴の定義域 | 50 | — | [`ANNS.ChapterI.definition_6_17_bounded`](../ANNS/ChapterI/UnboundedAdjoint.lean#L148) |
| [I.6.18](THEOREM_INDEX.md#i-6-18) | von Neumann の随伴と二重随伴 | 50 | — | [`ANNS.ChapterI.theorem_6_18_closed`](../ANNS/ChapterI/UnboundedAdjoint.lean#L153) |
| [I.6.19](THEOREM_INDEX.md#i-6-19) | Hilbert 複体の評価と閉値域 | 52 | — | [`ANNS.ChapterI.theorem_6_19`](../ANNS/ChapterI/HilbertComplex.lean#L289) |
| [I.6.20](THEOREM_INDEX.md#i-6-20) | 調和空間と直交分解 | 53 | 825 | [`ANNS.ChapterI.mini_6_20_i`](../ANNS/ChapterI/HilbertComplex.lean#L275) |
| [I.6.21](THEOREM_INDEX.md#i-6-21) | L² 空間の可分性 | 54 | — | [`ANNS.ChapterI.lemma_6_21`](../ANNS/ChapterI/L2Separability.lean#L96) |
| [I.6.22](THEOREM_INDEX.md#i-6-22) | 可算生成と L² 近似 | 54 | 826 | [`ANNS.ChapterI.mini_6_22`](../ANNS/ChapterI/L2Separability.lean#L108) |
| [I.6.23](THEOREM_INDEX.md#i-6-23) | 完全正規直交系 | 54 | — | [`ANNS.ChapterI.hilbert_6_23_exists_countable_basis`](../ANNS/ChapterI/CountableOrthonormal.lean#L52) |
| [I.6.24](THEOREM_INDEX.md#i-6-24) | 半ノルムの劣位集合 | 55 | 827 | [`ANNS.ChapterI.mini_6_24`](../ANNS/ChapterI/LocallyConvex.lean#L67) |
| [I.6.25](THEOREM_INDEX.md#i-6-25) | 半ノルムと連続線形写像 | 55 | 827 | [`ANNS.ChapterI.mini_6_25_i_iff_ii`](../ANNS/ChapterI/LocallyConvex.lean#L76) |
| [I.6.26](THEOREM_INDEX.md#i-6-26) | 局所凸空間の Hahn–Banach の定理 | 55 | — | [`ANNS.ChapterI.theorem_6_26`](../ANNS/ChapterI/FunctionalAnalysis.lean#L41) |
| [I.6.27](THEOREM_INDEX.md#i-6-27) | 0 < p < 1 の Lᵖ 空間 | 56 | 828 | [`ANNS.ChapterI.mini_6_27_i`](../ANNS/ChapterI/LpMetric.lean#L122) |
| [I.6.28](THEOREM_INDEX.md#i-6-28) | Lᵖ におけるほとんど至る所の同値 | 56 | — | [`ANNS.ChapterI.remark_6_28`](../ANNS/ChapterI/LpMetric.lean#L135) |
| [I.6.29](THEOREM_INDEX.md#i-6-29) | 定義　双対対と弱位相 | 57 | — | [`ANNS.ChapterI.definition_6_29`](../ANNS/ChapterI/DualPairs.lean#L100) |
| [I.6.30](THEOREM_INDEX.md#i-6-30) | Hausdorff 局所凸空間の分離双対 | 57 | 830 | [`ANNS.ChapterI.mini_6_30`](../ANNS/ChapterI/DualPairs.lean#L104) |
| [I.6.31](THEOREM_INDEX.md#i-6-31) | 連続双対の弱スター位相 | 58 | 830 | [`ANNS.ChapterI.mini_6_31`](../ANNS/ChapterI/DualPairs.lean#L110) |
| [I.6.32](THEOREM_INDEX.md#i-6-32) | 分離双対と弱位相の Hausdorff 性 | 58 | 830 | [`ANNS.ChapterI.mini_6_32`](../ANNS/ChapterI/DualPairs.lean#L115) |
| [I.6.33](THEOREM_INDEX.md#i-6-33) | 定義　位相ベクトル空間の有界集合 | 58 | — | [`ANNS.ChapterI.definition_6_33`](../ANNS/ChapterI/TVSBoundedness.lean#L64) |
| [I.6.34](THEOREM_INDEX.md#i-6-34) | 定義　有界性の用語と von Neumann 有界性 | 58 | — | [`ANNS.ChapterI.remark_6_34`](../ANNS/ChapterI/TVSBoundedness.lean#L68) |
| [I.6.35](THEOREM_INDEX.md#i-6-35) | Mackey の有界集合の定理 | 58 | — | [`ANNS.ChapterI.remark_6_35`](../ANNS/ChapterI/MackeyBoundedness.lean#L121) |
| [I.6.36](THEOREM_INDEX.md#i-6-36) | 半ノルムによる有界性の判定 | 58 | 831 | [`ANNS.ChapterI.mini_6_36`](../ANNS/ChapterI/TVSBoundedness.lean#L73) |
| [I.6.37](THEOREM_INDEX.md#i-6-37) | 定義　双対対の強位相 | 59 | — | [`ANNS.ChapterI.definition_6_37`](../ANNS/ChapterI/StrongTopologies.lean#L126) |
| [I.6.38](THEOREM_INDEX.md#i-6-38) | 連続双対の強位相とノルム位相 | 59 | 831 | [`ANNS.ChapterI.mini_6_38`](../ANNS/ChapterI/StrongDualTopology.lean#L153) |
| [I.6.39](THEOREM_INDEX.md#i-6-39) | 有界集合の像と強双対上の転置 | 59 | 832 | [`ANNS.ChapterI.mini_6_39_i`](../ANNS/ChapterI/StrongDualTopology.lean#L157) |
| [I.6.40](THEOREM_INDEX.md#i-6-40) | 定義　弱位相・弱スター位相・強位相 | 59 | — | [`ANNS.ChapterI.remark_6_40_weak`](../ANNS/ChapterI/StrongDualTopology.lean#L172) |
| [I.6.41](THEOREM_INDEX.md#i-6-41) | 滑らかな関数の半ノルム・完備性・Montel 性 | 60 | — | [`ANNS.SmoothFunctions.withANNSseminorms`](../ANNS/ChapterI/MultiIndexSeminorms.lean#L85) |
| [I.6.42](THEOREM_INDEX.md#i-6-42) | Fréchet 空間の距離・直積・商空間 | 60 | 832 | [`ANNS.Frechet.closed_quotient`](../ANNS/ChapterI/FrechetQuotient.lean#L139) |
| [I.6.43](THEOREM_INDEX.md#i-6-43) | 射影極限と整合的な列 | 61 | 835 | [`ANNS.Frechet.continuous_into_projectiveLimit_iff`](../ANNS/ChapterI/FrechetConstructions.lean#L77) |
| [I.6.44](THEOREM_INDEX.md#i-6-44) | テスト関数と狭義 LF 空間の完備性・有界集合 | 62 | — | [`ANNS.SmoothSupported.withANNSseminorms`](../ANNS/ChapterI/SupportedMultiIndex.lean#L115) |
| [I.6.45](THEOREM_INDEX.md#i-6-45) | テスト関数空間と Baire 性 | 62 | 836 | [`ANNS.SmoothFunctions.CompactCover.compact_subset_stage`](../ANNS/ChapterI/TestFunctionNotFrechet.lean#L28) |
| [I.6.46](THEOREM_INDEX.md#i-6-46) | Fréchet 空間と狭義 LF 空間の開写像定理 | 63 | — | [`ANNS.FrechetOpen.isOpenMap_surjective`](../ANNS/ChapterI/FrechetOpenMapping.lean#L146) |
| [I.6.47](THEOREM_INDEX.md#i-6-47) | 値域が第一類でない線形写像の全射性 | 63 | — | [`ANNS.FrechetOpen.isOpenMap_frechet`](../ANNS/ChapterI/FrechetOpenMapping.lean#L163) |
| [I.6.48](THEOREM_INDEX.md#i-6-48) | Fréchet 空間の閉値域定理 | 65 | — | [`ANNS.Frechet.closedRangeEquiv`](../ANNS/ChapterI/FrechetClosedRange.lean#L135) |
| [I.6.49](THEOREM_INDEX.md#i-6-49) | 各段階で連続な双線形形式と強双対 | 66 | — | [`ANNS.Distribution.extend`](../ANNS/ChapterI/DistributionExtension.lean#L101) |
| [I.6.50](THEOREM_INDEX.md#i-6-50) | 実直線上の分布と微分 | 68 | — | [`ANNS.Distribution.RealLine.regular`](../ANNS/ChapterI/RealDistributions.lean#L63) |
| [I.6.51](THEOREM_INDEX.md#i-6-51) | 正則分布と Heaviside 関数の微分 | 68 | 836 | [`ANNS.Distribution.RealLine.derivative`](../ANNS/ChapterI/RealDistributions.lean#L46) |
| [I.6.52](THEOREM_INDEX.md#i-6-52) | 双対複体とコホモロジーの強双対 | 69 | — | [`ANNS.TopologicalCohomology.iota_mk_mk`](../ANNS/ChapterI/TopologicalDualCohomology.lean#L80) |
| [I.6.53](THEOREM_INDEX.md#i-6-53) | 有界集合の持ち上げと比較写像の連続性 | 71 | — | [`ANNS.TopologicalCohomology.iota_continuous`](../ANNS/ChapterI/TopologicalDualCohomology.lean#L135) |
| [I.6.54](THEOREM_INDEX.md#i-6-54) | 強双対上の転置の閉値域 | 71 | — | [`ANNS.DualPair.strongTranspose_range`](../ANNS/ChapterI/StrongClosedTranspose.lean#L25) |
| [I.6.55](THEOREM_INDEX.md#i-6-55) | 有限次元余核と閉値域 | 71 | — | [`ANNS.FiniteCodimension.closed_range_frechet`](../ANNS/ChapterI/FiniteCodimensionClosed.lean#L71) |
| [I.6.56](THEOREM_INDEX.md#i-6-56) | Schwartz のコンパクト摂動定理 | 72 | — | [`ANNS.CompactPerturbation.schwartz`](../ANNS/ChapterI/Schwartz.lean#L103) |
| [I.6.57](THEOREM_INDEX.md#i-6-57) | 誘導写像とコホモロジーの有限次元性 | 75 | 837 | [`ANNS.CompactCohomology.finiteDimensional_hausdorff`](../ANNS/ChapterI/CompactCohomologyFinite.lean#L36) |

## §7

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.7.1](THEOREM_INDEX.md#i-7-1) | 二つの円周の一点和と基本群の非可換性 | 77 | 838 | [`ANNS.AlgebraicTopology.mini_7_1_i`](../ANNS/ChapterI/FundamentalGroups.lean#L39) |
| [I.7.2](THEOREM_INDEX.md#i-7-2) | 二枚の自明被覆 | 78 | — | [`ANNS.AlgebraicTopology.twoSheetHomeomorph`](../ANNS/ChapterI/TwoSheetedCovering.lean#L21) |
| [I.7.3](THEOREM_INDEX.md#i-7-3) | 円周の普遍被覆と局所同相 | 78 | — | [`ANNS.AlgebraicTopology.circleCover_covering`](../ANNS/ChapterI/CircleWinding.lean#L35) |
| [I.7.4](THEOREM_INDEX.md#i-7-4) | 持ち上げと部分群の判定条件 | 78 | — | [`ANNS.AlgebraicTopology.covering_induced_injective`](../ANNS/ChapterI/CoveringLifts.lean#L65) |
| [I.7.5](THEOREM_INDEX.md#i-7-5) | 巻き数と円周の基本群 | 79 | 838 | [`ANNS.AlgebraicTopology.circlePower_covering`](../ANNS/ChapterI/CirclePowerCovering.lean#L45) |
| [I.7.6](THEOREM_INDEX.md#i-7-6) | 円周のべき乗被覆と次数 | 79 | — | [`ANNS.AlgebraicTopology.circlePower_degree`](../ANNS/ChapterI/CirclePowerDegree.lean#L41) |
| [I.7.7](THEOREM_INDEX.md#i-7-7) | トーラスの被覆と曲面群 | 80 | — | [`ANNS.AlgebraicTopology.Cell.Surface.group_of_polygon`](../ANNS/ChapterI/SurfacePolygon.lean#L118) |
| [I.7.8](THEOREM_INDEX.md#i-7-8) | 定義　単体と単位多重円板の記号 | 82 | — | [`ANNS.Conventions.unitPolydisc`](../ANNS/ChapterI/PolydiscConvention.lean#L20) |
| [I.7.9](THEOREM_INDEX.md#i-7-9) | 特異 1 単体と境界 | 82 | — | [`ANNS.AlgebraicTopology.loopChain_boundary`](../ANNS/ChapterI/SingularPaths.lean#L42) |
| [I.7.10](THEOREM_INDEX.md#i-7-10) | 開被覆に対して小さい特異鎖 | 83 | — | [`ANNS.AlgebraicTopology.MayerVietorisCounterexample.chainDifference_not_surjective`](../ANNS/ChapterI/SingularMayerVietoris.lean#L114) |
| [I.7.11](THEOREM_INDEX.md#i-7-11) | 弧状連結空間の零次ホモロジー | 84 | — | [`ANNS.AlgebraicTopology.IntegralSingularHomology`](../ANNS/ChapterI/SingularHomology.lean#L74) |
| [I.7.12](THEOREM_INDEX.md#i-7-12) | 一次 Hurewicz 写像と可換化 | 84 | — | [`ANNS.AlgebraicTopology.Hurewicz.map`](../ANNS/ChapterI/HurewiczForward.lean#L45) |
| [I.7.13](THEOREM_INDEX.md#i-7-13) | ホモロジーのホモトピー不変性 | 85 | 839 | [`ANNS.AlgebraicTopology.IntegralSingularHomology`](../ANNS/ChapterI/SingularHomology.lean#L74) |
| [I.7.14](THEOREM_INDEX.md#i-7-14) | コンパクト凸体と閉単位球の同相 | 86 | — | [`ANNS.Cells.boundaryCellChart`](../ANNS/ChapterI/ConvexCells.lean#L44) |
| [I.7.15](THEOREM_INDEX.md#i-7-15) | 単純グラフと CW 複体の同相 | 88 | — | [`ANNS.CWGraph.Simple`](../ANNS/ChapterI/GraphEnds.lean#L63) |
| [I.7.16](THEOREM_INDEX.md#i-7-16) | 複素射影空間の CW 構造 | 88 | 839 | [`ANNS.Projective.cwStructure`](../ANNS/ChapterI/ProjectiveCW.lean#L106) |
| [I.7.17](THEOREM_INDEX.md#i-7-17) | 球面の整数係数ホモロジー | 88 | 840 | [`ANNS.Spheres.integral_formula`](../ANNS/ChapterI/SphereIntegralFormula.lean#L51) |
| [I.7.18](THEOREM_INDEX.md#i-7-18) | 次元の位相不変性 | 89 | 840 | [`ANNS.Spheres.mini_exercise_7_18`](../ANNS/ChapterI/SphereDimension.lean#L50) |
| [I.7.19](THEOREM_INDEX.md#i-7-19) | 三角形と無限単体分割 | 89 | 841 | [`ANNS.TriangleBoundary.chainHomologyZeroIso`](../ANNS/ChapterI/TriangleBoundaryComplex.lean#L60) |
| [I.7.20](THEOREM_INDEX.md#i-7-20) | 開星と良い被覆 | 90 | — | [`ANNS.SimplicialStars.Cells.Structure.lemma_7_20`](../ANNS/ChapterI/CWGoodCover.lean#L83) |
| [I.7.21](THEOREM_INDEX.md#i-7-21) | 非可換群の準同型と各点積 | 92 | — | [`ANNS.NonabelianCochains.pointwise_product_hom_iff`](../ANNS/ChapterI/NonabelianCochains.lean#L29) |
| [I.7.22](THEOREM_INDEX.md#i-7-22) | 普遍係数定理と係数拡大 | 93 | 842 | [`ANNS.AlgebraicTopology.mini_exercise_7_22_i`](../ANNS/ChapterI/SingularCohomology.lean#L48) |
| [I.7.23](THEOREM_INDEX.md#i-7-23) | 二次コホモロジーのねじれ | 94 | 843 | [`ANNS.AlgebraicTopology.mini_exercise_7_23`](../ANNS/ChapterI/UCTSingular.lean#L72) |
| [I.7.24](THEOREM_INDEX.md#i-7-24) | Čech コホモロジーと特異コホモロジー | 94 | — | [`ANNS.SimplicialStars.Cells.Structure.singularCechEquiv`](../ANNS/ChapterI/CWCech.lean#L36) |
| [I.7.25](THEOREM_INDEX.md#i-7-25) | 開星の有限交叉と平坦係数の原始形式 | 96 | — | [`ANNS.SimplicialStars.Cells.Structure.meetingOpen`](../ANNS/ChapterI/CWSmoothStars.lean#L30) |
| [I.7.26](THEOREM_INDEX.md#i-7-26) | Cousin データによる束の分類 | 98 | 843 | [`ANNS.CousinData.mini_exercise_7_26`](../ANNS/ChapterI/GaugeClassification.lean#L34) |
| [I.7.27](THEOREM_INDEX.md#i-7-27) | 開被覆の細分と束同型 | 98 | — | [`ANNS.CousinData.Cocycle.Refinement.cocycle`](../ANNS/ChapterI/CousinRefinement.lean#L35) |
| [I.7.28](THEOREM_INDEX.md#i-7-28) | 平坦束と離散化 | 99 | — | [`ANNS.ConnectedCovering.lemma_7_28`](../ANNS/ChapterI/ConnectedCovering.lean#L111) |
| [I.7.29](THEOREM_INDEX.md#i-7-29) | 回転の平坦線束と被覆次数 | 99 | — | [`ANNS.AlgebraicTopology.CircleSuspension.glued`](../ANNS/ChapterI/RotateGluing.lean#L47) |
| [I.7.30](THEOREM_INDEX.md#i-7-30) | 区間の細分とモノドロミーの積公式 | 101 | 844 | [`ANNS.CousinData.Cocycle.monodromyRepresentation`](../ANNS/ChapterI/FlatMonodromy.lean#L84) |
| [I.7.31](THEOREM_INDEX.md#i-7-31) | 平坦束とモノドロミー表現の分類 | 102 | — | [`ANNS.CousinData.Atlas.lemma_7_31_iff`](../ANNS/ChapterI/MonoNecessary.lean#L79) |
| [I.7.32](THEOREM_INDEX.md#i-7-32) | 可換構造群と一次コホモロジー | 103 | — | [`ANNS.CousinData.Flat.remark_7_32`](../ANNS/ChapterI/MonoAbelian.lean#L65) |
| [I.7.33](THEOREM_INDEX.md#i-7-33) | 平坦同型と束同型の違い | 103 | — | [`ANNS.AlgebraicTopology.CircleSuspension.generator`](../ANNS/ChapterI/RotateLines.lean#L65) |
| [I.7.34](THEOREM_INDEX.md#i-7-34) | ベクトル束上のエルミート計量の存在 | 107 | — | [`ANNS.HermitianMetric.ContinuousMetric`](../ANNS/ChapterI/HermitianMetric.lean#L111) |
| [I.7.35](THEOREM_INDEX.md#i-7-35) | 一般線形群とベクトル束 | 107 | — | [`ANNS.CousinData.Vector.lemma_7_35`](../ANNS/ChapterI/GaugeLinear.lean#L47) |
| [I.7.36](THEOREM_INDEX.md#i-7-36) | 平坦複素線束と指標 | 108 | — | [`ANNS.CousinData.Flat.lemma_7_36_unitary`](../ANNS/ChapterI/MonoLines.lean#L35) |
| [I.7.37](THEOREM_INDEX.md#i-7-37) | 位相的複素線束と二次整数係数コホモロジー | 108 | — | [`ANNS.LineClass.firstChern`](../ANNS/ChapterI/LineCanonical.lean#L47) |

## §8

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.8.1](THEOREM_INDEX.md#i-8-1) | 正則値の逆像と沈め込み | 111 | 845 | [`ANNS.SmoothSlices.regular_fiber`](../ANNS/ChapterI/RegularFiberEmbedding.lean#L36) |
| [I.8.2](THEOREM_INDEX.md#i-8-2) | 局所フロー | 111 | — | [`ANNS.ChapterI.proposition_8_2`](../ANNS/ChapterI/ManifoldFlows.lean#L110) |
| [I.8.3](THEOREM_INDEX.md#i-8-3) | 測地線方程式 | 113 | 846 | [`ANNS.NormalGeometry.integral_iff_geodesic`](../ANNS/ChapterI/NativeGeodesicEquation.lean#L50) |
| [I.8.4](THEOREM_INDEX.md#i-8-4) | 管状近傍定理 | 113 | — | [`ANNS.NormalTube.tubular_neighborhood`](../ANNS/ChapterI/TubularNeighborhood.lean#L44) |
| [I.8.5](THEOREM_INDEX.md#i-8-5) | ベクトル束の完全列の分裂 | 114 | — | [`ANNS.OrthogonalSplitting.split_surjection`](../ANNS/ChapterI/SmoothBundleExact.lean#L43) |
| [I.8.6](THEOREM_INDEX.md#i-8-6) | 指数写像 | 116 | — | [`ANNS.NormalGeometry.exponential`](../ANNS/ChapterI/NativeExponential.lean#L43) |
| [I.8.7](THEOREM_INDEX.md#i-8-7) | Ehresmann のファイバー束定理 | 116 | — | [`ANNS.Ehresmann.trivialization`](../ANNS/ChapterI/EhresmannFibration.lean#L36) |
| [I.8.8](THEOREM_INDEX.md#i-8-8) | フローと関数の変化 | 117 | — | [`ANNS.ChapterI.lemma_8_8`](../ANNS/ChapterI/FlowAffineCoordinate.lean#L56) |
| [I.8.9](THEOREM_INDEX.md#i-8-9) | 円周上の高さとセル | 121 | — | [`ANNS.CircleHeight.critical`](../ANNS/ChapterI/CircleHeightCritical.lean#L32) |
| [I.8.10](THEOREM_INDEX.md#i-8-10) | 臨界点での Hessian の座標変換 | 122 | 847 | [`ANNS.HessianCoordinateChange.matrix_congruent`](../ANNS/ChapterI/HessianMatrix.lean#L69) |
| [I.8.11](THEOREM_INDEX.md#i-8-11) | トーラスの臨界点・指数・ハンドル分解 | 122 | 848 | [`ANNS.TorusHeight.embedded_torus`](../ANNS/ChapterI/TorusRegular.lean#L64) |
| [I.8.12](THEOREM_INDEX.md#i-8-12) | 相対 Whitney 近似 | 125 | — | [`ANNS.RelativeSmoothing.whitney`](../ANNS/ChapterI/WhitneyManifold.lean#L35) |
| [I.8.13](THEOREM_INDEX.md#i-8-13) | ホモトピーの滑らかな近似 | 125 | — | [`ANNS.RelativeSmoothing.smooth_homotopy`](../ANNS/ChapterI/SmoothHomotopyGeneral.lean#L31) |
| [I.8.14](THEOREM_INDEX.md#i-8-14) | 滑らかな切断の位相 | 127 | — | [`ANNS.SmoothBundle.CoordinateCover.sectionEquiv`](../ANNS/ChapterI/SmoothBundleSections.lean#L111) |
| [I.8.15](THEOREM_INDEX.md#i-8-15) | 局所 Lᵖ 切断 | 128 | — | [`ANNS.SmoothBundle.CoordinateCover.measurableGluingEquiv`](../ANNS/ChapterI/MeasurableBundleFamilies.lean#L72) |
| [I.8.16](THEOREM_INDEX.md#i-8-16) | コンパクト台付き切断と LF 位相 | 129 | — | [`ANNS.SmoothBundle.CoordinateCover.testSpace_continuous_iff`](../ANNS/ChapterI/SmoothBundleTestFunctions.lean#L112) |
| [I.8.17](THEOREM_INDEX.md#i-8-17) | 高階微分の比較評価 | 129 | — | [`ANNS.SmoothBundle.CoordinateCover.withCoordinateSeminorms`](../ANNS/ChapterI/SmoothBundleSeminorms.lean#L53) |
| [I.8.18](THEOREM_INDEX.md#i-8-18) | 測度と連続汎関数 | 132 | — | [`ANNS.SmoothBundle.CoordinateCover.radonCurrent`](../ANNS/ChapterI/RadonCurrents.lean#L139) |
| [I.8.19](THEOREM_INDEX.md#i-8-19) | 微分形式と積分 | 132 | — | [`ANNS.OrientedAtlasIntegral.integral`](../ANNS/ChapterI/OrientedAtlasIntegration.lean#L51) |
| [I.8.20](THEOREM_INDEX.md#i-8-20) | 単体と積分 | 133 | — | [`ANNS.ManifoldSimplexCurrents.current`](../ANNS/ChapterI/ManifoldSimplexCurrents.lean#L59) |
| [I.8.21](THEOREM_INDEX.md#i-8-21) | 固有写像とカレント | 133 | — | [`ANNS.ManifoldPullback.properCurrent`](../ANNS/ChapterI/ProperManifoldCurrents.lean#L57) |
| [I.8.22](THEOREM_INDEX.md#i-8-22) | 外微分・接続・形式随伴・Stokes | 135 | — | [`ANNS.BundleConnection.admits_connection`](../ANNS/ChapterI/BundleConnectionExistence.lean#L45) |
| [I.8.23](THEOREM_INDEX.md#i-8-23) | Sobolev ノルムの同値性 | 137 | — | [`ANNS.SmoothBundle.CoordinateCover.sobolevChoiceEquiv`](../ANNS/ChapterI/SobolevChoiceEquivalence.lean#L86) |
| [I.8.24](THEOREM_INDEX.md#i-8-24) | 非コンパクトな場合の重み | 138 | — | [`ANNS.WeightedL2.weight_smooth`](../ANNS/ChapterI/WeightedL2MetricDependence.lean#L25) |
| [I.8.25](THEOREM_INDEX.md#i-8-25) | 円周上の Sobolev 空間 | 139 | — | [`ANNS.CircleStandard.chartFourierEquiv`](../ANNS/ChapterI/CircleChartCompletion.lean#L131) |
| [I.8.26](THEOREM_INDEX.md#i-8-26) | 微分作用素 | 144 | — | [`ANNS.SmoothBundle.CoordinateCover.DifferentialOperator`](../ANNS/ChapterI/BundleDifferentialOperator.lean#L31) |
| [I.8.27](THEOREM_INDEX.md#i-8-27) | 周期微分作用素 | 145 | — | [`ANNS.CircleOperators.scalarPrincipalSymbol`](../ANNS/ChapterI/CircleScalarSymbols.lean#L34) |
| [I.8.28](THEOREM_INDEX.md#i-8-28) | 対角微分作用素 | 145 | — | [`ANNS.IndefiniteElliptic.circleOperator_formula`](../ANNS/ChapterI/CircleIndefiniteOperator.lean#L33) |
| [I.8.29](THEOREM_INDEX.md#i-8-29) | 楕円型作用素の L² 事前評価 | 146 | — | [`ANNS.SmoothBundle.CoordinateCover.IsElliptic`](../ANNS/ChapterI/IntrinsicEllipticCharts.lean#L35) |
| [I.8.30](THEOREM_INDEX.md#i-8-30) | 楕円型正則性 | 147 | — | [`ANNS.SmoothBundle.CoordinateCover.elliptic_regular`](../ANNS/ChapterI/EllipticRegularity.lean#L66) |
| [I.8.31](THEOREM_INDEX.md#i-8-31) | コンパクト性 | 148 | — | [`ANNS.CompactSobolev.rellich`](../ANNS/ChapterI/RellichCriterion.lean#L29) |
| [I.8.32](THEOREM_INDEX.md#i-8-32) | 楕円型作用素の定義域と Fredholm 性 | 149 | — | [`ANNS.SmoothBundle.CoordinateCover.elliptic_closedRange`](../ANNS/ChapterI/EllipticBundleConsequences.lean#L50) |
| [I.8.33](THEOREM_INDEX.md#i-8-33) | コンパクト性による評価 | 149 | — | [`ANNS.SmoothBundle.CoordinateCover.elliptic_domain_complement`](../ANNS/ChapterI/EllipticBundleConsequences.lean#L67) |
| [I.8.34](THEOREM_INDEX.md#i-8-34) | スペクトルとレゾルベント | 150 | — | [`ANNS.SmoothBundle.CoordinateCover.elliptic_formal_spectralGap`](../ANNS/ChapterI/EllipticDecomposition.lean#L62) |
| [I.8.35](THEOREM_INDEX.md#i-8-35) | 計量・密度とノルム | 151 | — | [`ANNS.SmoothBundle.CoordinateCover.riemannianVolume_spec`](../ANNS/ChapterI/EllipticVolumeIntegral.lean#L41) |
| [I.8.36](THEOREM_INDEX.md#i-8-36) | Gårding の不等式 | 152 | — | [`ANNS.SmoothBundle.CoordinateCover.IsStronglyElliptic`](../ANNS/ChapterI/GardingStrongEllipticity.lean#L73) |
| [I.8.37](THEOREM_INDEX.md#i-8-37) | 局所 L² と弱微分 | 152 | — | [`ANNS.LocalWeakWirtinger.theorem_I_8_37`](../ANNS/ChapterI/LocalDbarSmoothRegularity.lean#L42) |
| [I.8.38](THEOREM_INDEX.md#i-8-38) | トーラスの畳み込みとエネルギー | 154 | 849 | [`ANNS.ComplexTorusNative.smoothMollify_original_data`](../ANNS/ChapterI/PeriodicLocalData.lean#L60) |
| [I.8.39](THEOREM_INDEX.md#i-8-39) | 局所データと正則性 | 155 | — | [`ANNS.LocalWeakWirtinger.lemma_I_8_39`](../ANNS/ChapterI/LocalDbarContinuousData.lean#L35) |
| [I.8.40](THEOREM_INDEX.md#i-8-40) | 分布解の楕円型正則性 | 156 | — | [`ANNS.SmoothBundle.CoordinateCover.DistributionAction`](../ANNS/ChapterI/EllipticDistributionSection.lean#L47) |
| [I.8.41](THEOREM_INDEX.md#i-8-41) | 滑らかな特異単体と積分 | 158 | — | [`ANNS.IntegerManifoldChains.homologyPeriod`](../ANNS/ChapterI/IntegerManifoldPeriods.lean#L87) |
| [I.8.42](THEOREM_INDEX.md#i-8-42) | 平坦係数でのホモトピー不変性 | 159 | — | [`ANNS.FlatMaps.homotopy_invariance`](../ANNS/ChapterI/FlatHomotopyInvariance.lean#L52) |
| [I.8.43](THEOREM_INDEX.md#i-8-43) | 可縮多様体の de Rham 複体 | 160 | — | [`ANNS.NativeContractible.zeroEquiv`](../ANNS/ChapterI/NativeContractibleCohomology.lean#L45) |
| [I.8.44](THEOREM_INDEX.md#i-8-44) | 単連結空間と平坦係数 | 161 | — | [`ANNS.CousinData.Cocycle.flat_trivializing_gauge`](../ANNS/ChapterI/FlatSimplyConnectedGauge.lean#L56) |
| [I.8.45](THEOREM_INDEX.md#i-8-45) | 星形領域での原始形式 | 161 | — | [`ANNS.FormHomotopy.poincare_positive`](../ANNS/ChapterI/RadialFormHomotopy.lean#L101) |
| [I.8.46](THEOREM_INDEX.md#i-8-46) | 円柱とコンパクト台 | 162 | — | [`ANNS.FlatMaps.cylinderEquiv`](../ANNS/ChapterI/FlatCylinderCohomology.lean#L45) |
| [I.8.47](THEOREM_INDEX.md#i-8-47) | 開立方体のコンパクト台付きコホモロジー | 164 | — | [`ANNS.FullChart.cubeIntegralClass_bijective`](../ANNS/ChapterI/CubeChartIntegration.lean#L121) |
| [I.8.48](THEOREM_INDEX.md#i-8-48) | 穴あき平面の閉形式 | 165 | 851 | [`ANNS.AngularForm.omega_closed`](../ANNS/ChapterI/AngularForm.lean#L46) |
| [I.8.49](THEOREM_INDEX.md#i-8-49) | 積分ペアリング・Poincaré 双対性と有限次元性 | 166 | — | [`ANNS.NativeFixedIntegration.PoincareHypotheses`](../ANNS/ChapterI/NativePoincareTheorem.lean#L65) |
| [I.8.50](THEOREM_INDEX.md#i-8-50) | Fréchet 複体と双対 | 169 | — | [`ANNS.TopologicalCohomology.dualityEquiv`](../ANNS/ChapterI/FrechetCohomologyDuality.lean#L43) |
| [I.8.51](THEOREM_INDEX.md#i-8-51) | 滑らかな特異鎖 | 170 | — | [`ANNS.SmoothSingular.chain_stokes`](../ANNS/ChapterI/SmoothSingularChains.lean#L80) |
| [I.8.52](THEOREM_INDEX.md#i-8-52) | カレントの Poincaré 補題 | 170 | — | [`ANNS.CompactCylinder.dual_homotopy_formula`](../ANNS/ChapterI/CompactCylinderDualHomotopy.lean#L62) |
| [I.8.53](THEOREM_INDEX.md#i-8-53) | 通常・コンパクト台付きの形式とカレントの積分比較 | 171 | — | [`ANNS.NativeFixedIntegration.ordinaryGeometricIntegrationEquiv`](../ANNS/ChapterI/NativeFiniteCoreComparison.lean#L69) |
| [I.8.54](THEOREM_INDEX.md#i-8-54) | de Rham の定理と特異コホモロジー | 172 | — | [`ANNS.FlatPrimalPeriods.ordinaryPeriodEquiv`](../ANNS/ChapterI/FlatPrimalPeriods.lean#L102) |
| [I.8.55](THEOREM_INDEX.md#i-8-55) | スカラーのカレントとコホモロジー | 174 | — | [`ANNS.NativeIdentityFlat.currentOrdinaryEquiv`](../ANNS/ChapterI/NativeIdentityCurrentSingular.lean#L52) |
| [I.8.56](THEOREM_INDEX.md#i-8-56) | 超曲面と連結成分 | 175 | — | [`ANNS.Hypersurface.NormalFrame.separation`](../ANNS/ChapterI/HypersurfaceSeparation.lean#L31) |
| [I.8.57](THEOREM_INDEX.md#i-8-57) | 円周から一点を除いた空間 | 176 | — | [`ANNS.Spheres.circle_complement_connected`](../ANNS/ChapterI/PuncturedCircle.lean#L37) |
| [I.8.58](THEOREM_INDEX.md#i-8-58) | 平面曲線による分離 | 176 | — | [`ANNS.Hypersurface.plane_separation`](../ANNS/ChapterI/PlaneSeparation.lean#L40) |
| [I.8.59](THEOREM_INDEX.md#i-8-59) | ユークリッド空間の微分形式 | 178 | 853 | [`ANNS.EuclideanHodge.miniExercise_I_8_59`](../ANNS/ChapterI/EuclideanScalarHodgeLaplacian.lean#L30) |
| [I.8.60](THEOREM_INDEX.md#i-8-60) | Hodge 作用素と主シンボル | 178 | — | [`ANNS.Hodge.laplacian`](../ANNS/ChapterI/HodgeLaplacian.lean#L51) |
| [I.8.61](THEOREM_INDEX.md#i-8-61) | 形式随伴と Hilbert 空間での随伴 | 183 | — | [`ANNS.Hodge.paired_dagger`](../ANNS/ChapterI/HodgeFormalAdjunction.lean#L51) |
| [I.8.62](THEOREM_INDEX.md#i-8-62) | 開区間上の作用素の定義域 | 186 | — | [`ANNS.IntervalAdjoint.inner_mismatch`](../ANNS/ChapterI/IntervalAdjointCounterexample.lean#L80) |
| [I.8.63](THEOREM_INDEX.md#i-8-63) | 完備多様体上の L² 理論 | 187 | — | [`ANNS.Hodge.flat_of_parallel`](../ANNS/ChapterI/HodgeTestForms.lean#L54) |
| [I.8.64](THEOREM_INDEX.md#i-8-64) | 閉じていない像の例 | 189 | — | [`ANNS.NonclosedRange.pmap_adjoint`](../ANNS/ChapterI/NonclosedHilbertRange.lean#L107) |
| [I.8.65](THEOREM_INDEX.md#i-8-65) | Aronszajn の一意接続定理 | 189 | — | [`ANNS.Carleman.ball_principle`](../ANNS/ChapterI/CarlemanBall.lean#L26) |
| [I.8.66](THEOREM_INDEX.md#i-8-66) | Greene–Wu の調和埋め込み | 190 | — | [`ANNS.GreeneWu.embedding`](../ANNS/ChapterI/GreeneTheorem.lean#L54) |
| [I.8.67](THEOREM_INDEX.md#i-8-67) | 沈め込みが定める葉層とホロノミー | 192 | — | [`ANNS.SmoothSlices.holonomy_identity`](../ANNS/ChapterI/SubmersionHolonomy.lean#L54) |
| [I.8.68](THEOREM_INDEX.md#i-8-68) | 平坦束の水平葉とモノドロミー | 192 | — | [`ANNS.CousinData.Cocycle.fixed_horizontal_leaf`](../ANNS/ChapterI/FixedHorizontalLeaf.lean#L52) |

## §9

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.9.1](THEOREM_INDEX.md#i-9-1) | Laurent 展開と環域の分解 | 197 | — | [`ANNS.AnnularCauchy.laurent`](../ANNS/ChapterI/AnnularLaurent.lean#L58) |
| [I.9.2](THEOREM_INDEX.md#i-9-2) | 正則関数の芽、収束冪級数とイデアル | 199 | 853 | [`ANNS.HolomorphicGerm.mini_exercise_9_2_i`](../ANNS/ChapterI/GermConvergent.lean#L86) |
| [I.9.3](THEOREM_INDEX.md#i-9-3) | 正値調和関数と Liouville の定理 | 201 | 854 | [`ANNS.OneVariable.mini_exercise_9_3`](../ANNS/ChapterI/PositiveHarmonic.lean#L39) |
| [I.9.4](THEOREM_INDEX.md#i-9-4) | 劣調和関数の局所可積分性 | 202 | — | [`ANNS.OneVariable.lemma_I_9_4`](../ANNS/ChapterI/SubmeanL1.lean#L88) |
| [I.9.5](THEOREM_INDEX.md#i-9-5) | 対数の劣調和性と Lelong–Poincaré 公式 | 203 | 855 | [`ANNS.OneVariable.mini_exercise_9_5`](../ANNS/ChapterI/LelongPoincare.lean#L33) |
| [I.9.6](THEOREM_INDEX.md#i-9-6) | 劣調和な代表元と分布の半正値性 | 203 | 856 | [`ANNS.OneVariable.mini_exercise_9_6`](../ANNS/ChapterI/SubharmonicCriterion.lean#L71) |
| [I.9.7](THEOREM_INDEX.md#i-9-7) | Poisson 核と一様上界 | 203 | 858 | [`ANNS.OneVariable.mini_exercise_9_7_integral`](../ANNS/ChapterI/SubmeanBoundary.lean#L49) |

## 章末問題

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [I.Ex.1](THEOREM_INDEX.md#i-ex-1) | 多項式の根と係数 | 204 | 862 | [`ANNS.RootContinuity.Rouche.lemma_1_3_rouche`](../ANNS/ChapterI/RootMatchingMetric.lean#L75) |
| [I.Ex.2](THEOREM_INDEX.md#i-ex-2) | 一般化 Hermitian 固有値の連続性 | 204 | 864 | [`ANNS.ChapterI.exercise_2`](../ANNS/ChapterI/OrderedEigenvalues.lean#L163) |
| [I.Ex.3](THEOREM_INDEX.md#i-ex-3) | 距離による有限開被覆の縮小 | 204 | 866 | [`ANNS.ChapterI.exercise_3`](../ANNS/ChapterI/MetricCoverExercise.lean#L83) |
| [I.Ex.4](THEOREM_INDEX.md#i-ex-4) | Diophantine 条件の測度と Baire 類 | 205 | 866 | [`ANNS.ChapterI.exercise_4_i`](../ANNS/ChapterI/DiophantineMeasure.lean#L174) |
| [I.Ex.5](THEOREM_INDEX.md#i-ex-5) | 二次元球面の Dirac カレント | 205 | 868 | [`ANNS.SpherePointCurrents.exists_primitive_iff`](../ANNS/ChapterI/SpherePointMasses.lean#L99) |
| [I.Ex.6](THEOREM_INDEX.md#i-ex-6) | Riemann 球面の二つの開集合と差写像 | 205 | 869 | [`ANNS.SphereDifference.constant_cokernel`](../ANNS/ChapterI/ConstantDifference.lean#L69) |
| [I.Ex.7](THEOREM_INDEX.md#i-ex-7) | 正則関数環の非 Noether 性 | 205 | 870 | [`ANNS.HolomorphicFunctionRing.not_noetherian`](../ANNS/ChapterI/HolomorphicNonNoetherian.lean#L70) |
