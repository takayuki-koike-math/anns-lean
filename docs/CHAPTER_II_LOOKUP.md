# Chapter II　番号別早見表

番号から証明の範囲へ、宣言名から Lean の該当行へ移動できます。列の数字は印刷ページです。
演習には Appendix の解答開始ページを載せています。定義・記号には「定義」を付けました。
各行に一つの宣言を示しています。関連する主要な宣言は `python3 scripts/lookup.py II.3.65 --lean` のように検索できます。

[使い方と適用範囲](CHAPTER_II_052.md) ・ [全章の索引](THEOREM_INDEX.md)

第II章の全節と章末問題を扱います。講義ノートの [Siegel の優収束定理 II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225)（本文207頁）は `Siegel` や `優収束` で検索できます。§1 の7項目は [この用例](../Examples/Siegel.lean) と同じく、`import ANNS.ChapterII.Siegel` で使えます。
宣言が多いときは `--limit 3` で先頭の 3 件を、`--match formula73` で関連する宣言を選べます。

[English](CHAPTER_II_LOOKUP.en.md)

## §1

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [II.1.1](THEOREM_INDEX.md#ii-1-1) | Siegel の優収束定理 | 207 | — | [`SiegelMajorant.theorem_II_1_1`](../ANNS/ChapterII/Siegel/SiegelMajorantTheorem.lean#L169) |
| [II.1.2](THEOREM_INDEX.md#ii-1-2) | 形式解の係数の漸化式 | 207 | — | [`SiegelMajorant.complex_formal_equation_iff_recurrence`](../ANNS/ChapterII/Siegel/ComplexFormalEquation.lean#L243) |
| [II.1.3](THEOREM_INDEX.md#ii-1-3) | 優級数の M = R = 1 への帰着 | 209 | — | [`SiegelMajorant.remark_II_1_3`](../ANNS/ChapterII/Siegel/Remarks.lean#L52) |
| [II.1.4](THEOREM_INDEX.md#ii-1-4) | Siegel の組合せ不等式 | 210 | — | [`SiegelMajorant.lemma_II_1_4`](../ANNS/ChapterII/Siegel/LemmaII1_4.lean#L137) |
| [II.1.5](THEOREM_INDEX.md#ii-1-5) | 形式解の係数と優級数の比較 | 212 | — | [`SiegelMajorant.lemma_II_1_5`](../ANNS/ChapterII/Siegel/Remarks.lean#L118) |
| [II.1.6](THEOREM_INDEX.md#ii-1-6) | 減少列に沿った小分母の積の評価 | 212 | — | [`SiegelMajorant.lemma_II_1_6`](../ANNS/ChapterII/Siegel/LemmaII1_6.lean#L107) |
| [II.1.7](THEOREM_INDEX.md#ii-1-7) | 再帰的な優数列の指数増大評価 | 214 | — | [`SiegelMajorant.lemma_II_1_7`](../ANNS/ChapterII/Siegel/LemmaII1_7.lean#L179) |

## §2

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [II.2.1](THEOREM_INDEX.md#ii-2-1) | 最大固有値に属する固有ベクトルの符号 | 219 | — | [`ANNS.ChapterII.lemma_2_1`](../ANNS/ChapterII/GraphSpectral.lean#L126) |
| [II.2.2](THEOREM_INDEX.md#ii-2-2) | グラフ行列の最大固有値と正の実数解・整数解 | 219 | — | [`ANNS.ChapterII.proposition_2_2_integer`](../ANNS/ChapterII/GraphInteger.lean#L166) |
| [II.2.3](THEOREM_INDEX.md#ii-2-3) | グラフ行列の符号と整数解の初等証明 | 219 | 871 | [`ANNS.ChapterII.mini_exercise_2_3_sign`](../ANNS/ChapterII/GraphElementary.lean#L74) |
| [II.2.4](THEOREM_INDEX.md#ii-2-4) | 正の対角シフトによる符号判定 | 219 | 871 | [`ANNS.ChapterII.mini_exercise_2_4_integer`](../ANNS/ChapterII/GraphShiftExercises.lean#L186) |
| [II.2.5](THEOREM_INDEX.md#ii-2-5) | 対称非負行列の Perron–Frobenius の定理 | 220 | — | [`ANNS.ChapterII.theorem_2_5`](../ANNS/ChapterII/PerronFrobenius.lean#L122) |

## §3

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [II.3.1](THEOREM_INDEX.md#ii-3-1) | 定義　反対圏 | 223 | — | [`ANNS.ChapterII.example_3_1`](../ANNS/ChapterII/OppositeExercises.lean#L25) |
| [II.3.2](THEOREM_INDEX.md#ii-3-2) | 反対圏の圏公理と反変性 | 223 | 872 | [`ANNS.ChapterII.mini_exercise_3_2`](../ANNS/ChapterII/OppositeExercises.lean#L44) |
| [II.3.3](THEOREM_INDEX.md#ii-3-3) | 定義　同型と逆射の一意性 | 224 | — | [`ANNS.ChapterII.definition_3_3`](../ANNS/ChapterII/IsomorphismCriteria.lean#L20) |
| [II.3.4](THEOREM_INDEX.md#ii-3-4) | アーベル群と加群の同型判定 | 224 | — | [`ANNS.ChapterII.remark_3_4_ab`](../ANNS/ChapterII/IsomorphismCriteria.lean#L31) |
| [II.3.5](THEOREM_INDEX.md#ii-3-5) | 恒等関手 | 226 | — | [`ANNS.ChapterII.example_3_5`](../ANNS/ChapterII/BasicFunctors.lean#L20) |
| [II.3.6](THEOREM_INDEX.md#ii-3-6) | 忘却関手 | 226 | — | [`ANNS.ChapterII.example_3_6_grp`](../ANNS/ChapterII/BasicFunctors.lean#L26) |
| [II.3.7](THEOREM_INDEX.md#ii-3-7) | コホモロジー関手 | 226 | — | [`ANNS.ChapterII.example_3_7`](../ANNS/ChapterII/CochainFunctors.lean#L19) |
| [II.3.8](THEOREM_INDEX.md#ii-3-8) | 図式と順序集合の推移射 | 227 | — | [`ANNS.ChapterII.example_3_8`](../ANNS/ChapterII/BasicFunctors.lean#L37) |
| [II.3.9](THEOREM_INDEX.md#ii-3-9) | 共変・反変 Hom 関手 | 227 | — | [`ANNS.ChapterII.example_3_9_covariant`](../ANNS/ChapterII/BasicFunctors.lean#L45) |
| [II.3.10](THEOREM_INDEX.md#ii-3-10) | 微分が定める自然変換 | 228 | — | [`ANNS.ChapterII.example_3_10`](../ANNS/ChapterII/CochainFunctors.lean#L31) |
| [II.3.11](THEOREM_INDEX.md#ii-3-11) | 自由加群の生成元での評価の自然同型 | 229 | — | [`ANNS.ChapterII.remark_3_11`](../ANNS/ChapterII/FreeEvaluationIso.lean#L20) |
| [II.3.12](THEOREM_INDEX.md#ii-3-12) | 定義　普遍射と一意分解 | 230 | — | [`ANNS.ChapterII.UniversalFrom`](../ANNS/ChapterII/UniversalMorphisms.lean#L20) |
| [II.3.13](THEOREM_INDEX.md#ii-3-13) | 普遍射の一意同型 | 231 | — | [`ANNS.ChapterII.proposition_3_13`](../ANNS/ChapterII/UniversalMorphisms.lean#L58) |
| [II.3.14](THEOREM_INDEX.md#ii-3-14) | 米田の補題と自然性 | 232 | — | [`ANNS.ChapterII.theorem_3_14`](../ANNS/ChapterII/Yoneda.lean#L21) |
| [II.3.15](THEOREM_INDEX.md#ii-3-15) | 普遍射から随伴関手の構成 | 234 | — | [`ANNS.ChapterII.proposition_3_15_adjunction`](../ANNS/ChapterII/UniversalAdjunction.lean#L58) |
| [II.3.16](THEOREM_INDEX.md#ii-3-16) | 定義　随伴と普遍射 | 235 | — | [`ANNS.ChapterII.adjunction_universalFrom`](../ANNS/ChapterII/AdjunctionUniversal.lean#L18) |
| [II.3.17](THEOREM_INDEX.md#ii-3-17) | 自由加群と忘却関手の随伴 | 236 | — | [`ANNS.ChapterII.example_3_17`](../ANNS/ChapterII/FreeModuleAdjunction.lean#L23) |
| [II.3.18](THEOREM_INDEX.md#ii-3-18) | 定義　有向集合と共終部分集合 | 237 | — | [`ANNS.ChapterII.CofinalIndices`](../ANNS/ChapterII/DirectedIndices.lean#L24) |
| [II.3.19](THEOREM_INDEX.md#ii-3-19) | 定義　帰納系・射影系と共終性 | 237 | — | [`ANNS.ChapterII.InductiveSystem`](../ANNS/ChapterII/IndexSystemFunctors.lean#L21) |
| [II.3.20](THEOREM_INDEX.md#ii-3-20) | 基本近傍系と共終性 | 238 | — | [`ANNS.ChapterII.FundamentalNeighborhoodSystem`](../ANNS/ChapterII/NeighborhoodIndices.lean#L58) |
| [II.3.21](THEOREM_INDEX.md#ii-3-21) | 定義　フィルター圏と逆フィルター圏 | 239 | — | [`ANNS.ChapterII.CofilteredIndexCategory`](../ANNS/ChapterII/DirectedIndices.lean#L76) |
| [II.3.22](THEOREM_INDEX.md#ii-3-22) | 関手圏の局所小性 | 241 | — | [`ANNS.ChapterII.remark_3_22`](../ANNS/ChapterII/LimitUniversalArrows.lean#L20) |
| [II.3.23](THEOREM_INDEX.md#ii-3-23) | 定義　対角関手の普遍射と極限・余極限 | 241 | — | [`ANNS.ChapterII.definition_3_23_limit`](../ANNS/ChapterII/LimitUniversalArrows.lean#L30) |
| [II.3.24](THEOREM_INDEX.md#ii-3-24) | 定義　圏の有限表示と道の合同関係 | 244 | — | [`ANNS.ChapterII.definition_3_24`](../ANNS/ChapterII/FinitePresentations.lean#L27) |
| [II.3.25](THEOREM_INDEX.md#ii-3-25) | 一辺・一ループ・逆ループと有限圏の表示 | 244 | — | [`ANNS.ChapterII.example_3_25_arrow`](../ANNS/ChapterII/WalkingArrowPaths.lean#L65) |
| [II.3.26](THEOREM_INDEX.md#ii-3-26) | 始対象・終対象による極限と最大元を持つ有向集合 | 246 | 873 | [`ANNS.ChapterII.mini_exercise_3_26_i`](../ANNS/ChapterII/EndpointLimits.lean#L24) |
| [II.3.27](THEOREM_INDEX.md#ii-3-27) | 加群の核と余核 | 247 | — | [`ANNS.ChapterII.example_3_27_cokernel`](../ANNS/ChapterII/ModuleKernelExamples.lean#L27) |
| [II.3.28](THEOREM_INDEX.md#ii-3-28) | 滑らかな多様体の圏で存在しない等化子 | 247 | — | [`ANNS.ChapterII.example_3_28`](../ANNS/ChapterII/SmoothEqualizer.lean#L76) |
| [II.3.29](THEOREM_INDEX.md#ii-3-29) | 座標軸の持ち上げと接ベクトルによる等化子の不存在 | 247 | 875 | [`ANNS.ChapterII.mini_exercise_3_29`](../ANNS/ChapterII/SmoothEqualizer.lean#L60) |
| [II.3.30](THEOREM_INDEX.md#ii-3-30) | 加群のファイバー積 | 247 | — | [`ANNS.ChapterII.example_3_30`](../ANNS/ChapterII/ModuleFiberProduct.lean#L48) |
| [II.3.31](THEOREM_INDEX.md#ii-3-31) | 集合・位相空間・群・加群の積 | 248 | — | [`ANNS.ChapterII.example_3_31`](../ANNS/ChapterII/BinaryUniversalExamples.lean#L20) |
| [II.3.32](THEOREM_INDEX.md#ii-3-32) | 集合の余積と普遍性 | 248 | — | [`ANNS.ChapterII.example_3_32`](../ANNS/ChapterII/BinaryUniversalExamples.lean#L39) |
| [II.3.33](THEOREM_INDEX.md#ii-3-33) | 直和と直積の比較・有限双積・整数列の非可算性 | 249 | — | [`ANNS.ChapterII.example_3_33_prod`](../ANNS/ChapterII/DirectSumComparison.lean#L23) |
| [II.3.34](THEOREM_INDEX.md#ii-3-34) | 積圏上の極限・余極限と順序交換 | 249 | — | [`ANNS.ChapterII.proposition_3_34_colimit`](../ANNS/ChapterII/Limits.lean#L34) |
| [II.3.35](THEOREM_INDEX.md#ii-3-35) | フィルター余極限と有限極限の交換 | 250 | — | [`ANNS.ChapterII.proposition_3_35`](../ANNS/ChapterII/Limits.lean#L150) |
| [II.3.36](THEOREM_INDEX.md#ii-3-36) | 随伴関手による極限と余極限の保存 | 250 | — | [`ANNS.ChapterII.proposition_3_36_i`](../ANNS/ChapterII/Adjunctions.lean#L19) |
| [II.3.37](THEOREM_INDEX.md#ii-3-37) | 冪集合の像・逆像の随伴と反例 | 252 | 876 | [`ANNS.ChapterII.mini_exercise_3_37_i`](../ANNS/ChapterII/SetAdjunctionExercise.lean#L42) |
| [II.3.38](THEOREM_INDEX.md#ii-3-38) | 定義　左完全・右完全・完全関手と短完全列による判定 | 253 | — | [`ANNS.ChapterII.LeftExact`](../ANNS/ChapterII/ExactnessCriteria.lean#L19) |
| [II.3.39](THEOREM_INDEX.md#ii-3-39) | 分裂短完全列から加法性を導く | 254 | — | [`ANNS.ChapterII.remark_3_39_left`](../ANNS/ChapterII/ExactnessCriteria.lean#L23) |
| [II.3.40](THEOREM_INDEX.md#ii-3-40) | 完全性と有限極限・有限余極限 | 254 | — | [`ANNS.ChapterII.proposition_3_40_exact`](../ANNS/ChapterII/Adjunctions.lean#L39) |
| [II.3.41](THEOREM_INDEX.md#ii-3-41) | テンソル積と内部 Hom の随伴と極限 | 255 | — | [`ANNS.ChapterII.example_3_41_adj`](../ANNS/ChapterII/TensorHomLimits.lean#L26) |
| [II.3.42](THEOREM_INDEX.md#ii-3-42) | 図式の各点での短完全性と極限・余極限 | 255 | — | [`ANNS.ChapterII.pointwise_shortExact`](../ANNS/ChapterII/ExactDiagramLimits.lean#L21) |
| [II.3.43](THEOREM_INDEX.md#ii-3-43) | フィルター余極限の完全性 | 256 | — | [`ANNS.ChapterII.proposition_3_43`](../ANNS/ChapterII/ExactDiagramLimits.lean#L42) |
| [II.3.44](THEOREM_INDEX.md#ii-3-44) | コホモロジーとフィルター余極限の交換 | 256 | — | [`ANNS.ChapterII.corollary_3_44`](../ANNS/ChapterII/FilteredCohomology.lean#L32) |
| [II.3.45](THEOREM_INDEX.md#ii-3-45) | 加群・複体の完備性と AB3・AB3* | 256 | — | [`ANNS.ChapterII.remark_3_45_modules`](../ANNS/ChapterII/ModuleDiagramCompleteness.lean#L19) |
| [II.3.46](THEOREM_INDEX.md#ii-3-46) | 定義　入射分解による右導来関手と分解の独立性 | 258 | — | [`ANNS.ChapterII.definition_3_46`](../ANNS/ChapterII/DerivedFunctorBasics.lean#L20) |
| [II.3.47](THEOREM_INDEX.md#ii-3-47) | 右導来関手の長完全列・接続射と自然性 | 258 | — | [`ANNS.ChapterII.proposition_3_47_i`](../ANNS/ChapterII/DerivedFunctorBasics.lean#L39) |
| [II.3.48](THEOREM_INDEX.md#ii-3-48) | 定義　非輪状対象と入射対象の消滅 | 259 | — | [`ANNS.ChapterII.definition_3_48`](../ANNS/ChapterII/DerivedFunctorBasics.lean#L48) |
| [II.3.49](THEOREM_INDEX.md#ii-3-49) | 非輪状分解定理と比較同型の自然性 | 259 | — | [`ANNS.ChapterII.proposition_3_49`](../ANNS/ChapterII/AcyclicResolution.lean#L53) |
| [II.3.50](THEOREM_INDEX.md#ii-3-50) | 定義　前層・制限と層の貼り合わせ | 261 | — | [`ANNS.ChapterII.definition_3_50`](../ANNS/ChapterII/PresheafGluing.lean#L20) |
| [II.3.51](THEOREM_INDEX.md#ii-3-51) | 空集合上の切断 | 262 | — | [`ANNS.ChapterII.remark_3_51`](../ANNS/ChapterII/PresheafGluing.lean#L35) |
| [II.3.52](THEOREM_INDEX.md#ii-3-52) | 積と等化子による層条件 | 262 | — | [`ANNS.ChapterII.remark_3_52`](../ANNS/ChapterII/PresheafGluing.lean#L42) |
| [II.3.53](THEOREM_INDEX.md#ii-3-53) | 層の圏の充満埋め込み | 263 | — | [`ANNS.ChapterII.remark_3_53`](../ANNS/ChapterII/PresheafGluing.lean#L46) |
| [II.3.54](THEOREM_INDEX.md#ii-3-54) | 定数前層と局所定数関数の層 | 263 | — | [`ANNS.ChapterII.example_3_54`](../ANNS/ChapterII/ConstantGluingObstruction.lean#L26) |
| [II.3.55](THEOREM_INDEX.md#ii-3-55) | 正則関数の原点での茎と収束冪級数 | 264 | — | [`ANNS.ChapterII.example_3_55`](../ANNS/ChapterII/HolomorphicStalkAtOrigin.lean#L18) |
| [II.3.56](THEOREM_INDEX.md#ii-3-56) | 層化の普遍性と茎の同型 | 264 | — | [`ANNS.ChapterII.proposition_3_56`](../ANNS/ChapterII/SheafificationStalkIso.lean#L23) |
| [II.3.57](THEOREM_INDEX.md#ii-3-57) | エタール空間と連続切断による層の復元 | 265 | — | [`ANNS.ChapterII.remark_3_57`](../ANNS/ChapterII/EtaleSectionEquivalence.lean#L26) |
| [II.3.58](THEOREM_INDEX.md#ii-3-58) | 加群層のアーベル圏と茎による完全性の判定 | 266 | — | [`ANNS.ChapterII.SheafModules.cokernelStalkIso`](../ANNS/ChapterII/SheafModuleCriteria.lean#L31) |
| [II.3.59](THEOREM_INDEX.md#ii-3-59) | 部分対象と部分層の同一視 | 266 | — | [`ANNS.ChapterII.remark_3_59`](../ANNS/ChapterII/SubsheafImages.lean#L20) |
| [II.3.60](THEOREM_INDEX.md#ii-3-60) | 茎・局所持ち上げと大域切断の非全射性 | 267 | — | [`ANNS.ChapterII.AnnularExponential.remark_3_60_counterexample`](../ANNS/ChapterII/ExponentialNotSurjective.lean#L50) |
| [II.3.61](THEOREM_INDEX.md#ii-3-61) | 定義　切断関手の右導来関手と層コホモロジー | 268 | — | [`ANNS.ChapterII.sheafCohomology`](../ANNS/ChapterII/SheafCohomology.lean#L28) |
| [II.3.62](THEOREM_INDEX.md#ii-3-62) | 定義　脆弱層・軟層・細層と閉集合上の切断 | 269 | — | [`ANNS.ChapterII.SheafModules.IsFlabby`](../ANNS/ChapterII/FlabbyModuleSheaves.lean#L25) |
| [II.3.63](THEOREM_INDEX.md#ii-3-63) | 脆弱層・軟層・細層の非輪状性と軟な環の加群 | 270 | — | [`ANNS.ChapterII.SheafModules.proposition_3_63_i`](../ANNS/ChapterII/FlabbyAcyclic.lean#L73) |
| [II.3.64](THEOREM_INDEX.md#ii-3-64) | 連続関数・滑らかな関数の層上の加群と 1 の分割 | 270 | — | [`ANNS.ChapterII.FunctionRegularity.example_3_64_continuous`](../ANNS/ChapterII/ContinuousModulesFine.lean#L66) |
| [II.3.65](THEOREM_INDEX.md#ii-3-65) | 微分形式とカレントの分解による比較 | 271 | — | [`ANNS.ChapterII.LocalDeRham.formula85`](../ANNS/ChapterII/LocalDRFormula85.lean#L33) |
| [II.3.66](THEOREM_INDEX.md#ii-3-66) | 係数の制限と分解の各項の非輪状性 | 272 | — | [`ANNS.ChapterII.LocalDeRham.remark_3_66_forms`](../ANNS/ChapterII/LocalDRAdditive.lean#L34) |
| [II.3.67](THEOREM_INDEX.md#ii-3-67) | 加群層の Mayer–Vietoris 長完全列と接続写像の符号 | 273 | — | [`ANNS.ChapterII.SheafModules.OpenDerived.proposition_3_67_modules`](../ANNS/ChapterII/OpenDerivedSequence.lean#L37) |
| [II.3.68](THEOREM_INDEX.md#ii-3-68) | 定義　台の族と台付き切断の部分加群 | 275 | — | [`ANNS.ChapterII.SheafModules.Supports`](../ANNS/ChapterII/SupportFamilies.lean#L24) |
| [II.3.69](THEOREM_INDEX.md#ii-3-69) | 台付き切断の左完全性と導来関手 | 275 | — | [`ANNS.ChapterII.SheafModules.gamma`](../ANNS/ChapterII/SupportedSections.lean#L48) |
| [II.3.70](THEOREM_INDEX.md#ii-3-70) | 台付きコホモロジーの非輪状性と分解による計算 | 276 | — | [`ANNS.ChapterII.SheafModules.proposition_3_70_i`](../ANNS/ChapterII/AcyclicSupports.lean#L27) |
| [II.3.71](THEOREM_INDEX.md#ii-3-71) | 閉集合に台をもつ局所コホモロジーの長完全列 | 277 | — | [`ANNS.ChapterII.SheafModules.Localization.proposition_3_71_modules`](../ANNS/ChapterII/LocalizationSequence.lean#L49) |
| [II.3.72](THEOREM_INDEX.md#ii-3-72) | コンパクト台とコンパクト集合の補集合上のコホモロジーの帰納極限 | 277 | — | [`ANNS.ChapterII.SheafModules.Localization.proposition_3_72_modules`](../ANNS/ChapterII/LocalizationCompact.lean#L39) |
| [II.3.73](THEOREM_INDEX.md#ii-3-73) | コンパクト台の微分形式とカレントの分解比較 | 278 | — | [`ANNS.ChapterII.LocalDeRham.formula73`](../ANNS/ChapterII/LocalDRFormula73.lean#L32) |
| [II.3.74](THEOREM_INDEX.md#ii-3-74) | コンパクト台の Mayer–Vietoris 長完全列と細層での接続公式 | 279 | — | [`ANNS.ChapterII.SheafModules.CompactMV.Intrinsic.proposition_3_74_modules`](../ANNS/ChapterII/IntrinsicModuleSequence.lean#L70) |
| [II.3.75](THEOREM_INDEX.md#ii-3-75) | 順序付き Čech 複体と大域切断 | 283 | — | [`ANNS.ChapterII.OrderedCech.example_3_75`](../ANNS/ChapterII/CechGlobalSections.lean#L104) |
| [II.3.76](THEOREM_INDEX.md#ii-3-76) | 定義　被覆の細分と写像の選び方によらないこと | 283 | — | [`ANNS.ChapterII.OrderedCech.Refinement`](../ANNS/ChapterII/CechRefinement.lean#L28) |
| [II.3.77](THEOREM_INDEX.md#ii-3-77) | 定義　全被覆の帰納極限としての Čech コホモロジー | 284 | — | [`ANNS.ChapterII.OrderedCech.definition_3_77`](../ANNS/ChapterII/CechDirectLimit.lean#L48) |
| [II.3.78](THEOREM_INDEX.md#ii-3-78) | 定義　Leray 被覆と単射層の例 | 284 | — | [`ANNS.ChapterII.OrderedCech.Leray`](../ANNS/ChapterII/CechLeray.lean#L39) |
| [II.3.79](THEOREM_INDEX.md#ii-3-79) | Čech 比較射・Leray の定理・パラコンパクト Hausdorff 空間の比較同型 | 285 | — | [`ANNS.ChapterII.OrderedCech.Comparison.theorem_3_79_i`](../ANNS/ChapterII/CechCanonicalComparison.lean#L47) |
| [II.3.80](THEOREM_INDEX.md#ii-3-80) | Čech 接続射と層コホモロジーの接続射の一致 | 288 | — | [`ANNS.ChapterII.OrderedCech.Comparison.boundary_compare`](../ANNS/ChapterII/CechDerivedBoundary.lean#L46) |
| [II.3.81](THEOREM_INDEX.md#ii-3-81) | 局所定数層・開星被覆と特異コホモロジー | 290 | — | [`ANNS.ChapterII.OrderedCech.TopologicalComparison.proposition_3_81`](../ANNS/ChapterII/ConvexGoodComparison.lean#L60) |
| [II.3.82](THEOREM_INDEX.md#ii-3-82) | de Rham・特異・Čech コホモロジーの比較 | 290 | — | [`ANNS.ChapterII.LocalDeRham.example_3_82_forms`](../ANNS/ChapterII/LocalDRCechScalar.lean#L54) |
| [II.3.83](THEOREM_INDEX.md#ii-3-83) | 平坦束の平行切断の層と de Rham 比較 | 290 | — | [`ANNS.ChapterII.LocalDeRham.example_3_83_cech`](../ANNS/ChapterII/LocalDRGlobalCech.lean#L43) |
| [II.3.84](THEOREM_INDEX.md#ii-3-84) | 局所原始関数と 1 次 Čech 類の符号・周期 | 290 | — | [`ANNS.ChapterII.Primitive.example_3_84_singular`](../ANNS/ChapterII/PrimitiveOrdinary.lean#L61) |
| [II.3.85](THEOREM_INDEX.md#ii-3-85) | 平坦束の同型類・一次 Čech 類と逆モノドロミー | 291 | — | [`ANNS.ChapterII.Transition.FlatClass.remark_3_85`](../ANNS/ChapterII/TransitionClass.lean#L74) |
| [II.3.86](THEOREM_INDEX.md#ii-3-86) | 連続指数完全列・第1 Chern 類と複素直線束の分類 | 292 | — | [`ANNS.ChapterII.ContinuousAtlas.example_3_86_lines`](../ANNS/ChapterII/ContinuousAtlasClassification.lean#L79) |
| [II.3.87](THEOREM_INDEX.md#ii-3-87) | 滑らかな指数完全列と位相的な第1 Chern 類との一致 | 293 | — | [`ANNS.ChapterII.SmoothExponentialSequence.example_3_87`](../ANNS/ChapterII/SmoothChernClass.lean#L66) |
| [II.3.88](THEOREM_INDEX.md#ii-3-88) | 整数係数から複素係数への単射と平坦複素直線束の位相的自明性 | 294 | 878 | [`ANNS.ChapterII.ContinuousAtlas.mini_exercise_3_88_i_lc`](../ANNS/ChapterII/FlatChernLocally.lean#L44) |
| [II.3.89](THEOREM_INDEX.md#ii-3-89) | 定義　環付き空間・局所環付き空間 | 294 | — | [`ANNS.ChapterII.Ringed.definition_3_89`](../ANNS/ChapterII/RingedBasics.lean#L28) |
| [II.3.90](THEOREM_INDEX.md#ii-3-90) | 定義　構造層の記号と連続・正則関数の例 | 294 | — | [`ANNS.ChapterII.Ringed.structureSheaf`](../ANNS/ChapterII/RingedBasics.lean#L35) |
| [II.3.91](THEOREM_INDEX.md#ii-3-91) | 茎の極大イデアル・剰余体と局所準同型 | 295 | — | [`ANNS.ChapterII.Ringed.remark_3_91`](../ANNS/ChapterII/RingedBasics.lean#L37) |
| [II.3.92](THEOREM_INDEX.md#ii-3-92) | 定義　環付き空間の射と局所性 | 295 | — | [`ANNS.ChapterII.Ringed.definition_3_92`](../ANNS/ChapterII/RingedBasics.lean#L53) |
| [II.3.93](THEOREM_INDEX.md#ii-3-93) | 構造層の射の随伴による表示 | 296 | — | [`ANNS.ChapterII.Ringed.adjointSharp`](../ANNS/ChapterII/RingedBasics.lean#L69) |
| [II.3.94](THEOREM_INDEX.md#ii-3-94) | 複素局所環付き空間の圏・射の合成 | 297 | 879 | [`ANNS.ChapterII.Ringed.LocRingSpC.mini_exercise_3_94`](../ANNS/ChapterII/RingedCategory.lean#L81) |
| [II.3.95](THEOREM_INDEX.md#ii-3-95) | 剰余体を用いた切断の値と射との両立 | 297 | — | [`ANNS.ChapterII.Ringed.LocRingSpC.remark_3_95`](../ANNS/ChapterII/RingedValues.lean#L66) |
| [II.3.96](THEOREM_INDEX.md#ii-3-96) | 複素数体に付随する一点空間と終対象 | 298 | — | [`ANNS.ChapterII.Ringed.LocRingSpC.remark_3_96`](../ANNS/ChapterII/RingedPoint.lean#L75) |
| [II.3.97](THEOREM_INDEX.md#ii-3-97) | 滑らかな多様体を局所環付き空間として復元 | 298 | — | [`ANNS.ChapterII.Ringed.LocRingSpC.example_3_97_characterization`](../ANNS/ChapterII/RingedReconstructManifold.lean#L73) |
| [II.3.98](THEOREM_INDEX.md#ii-3-98) | 点への逆像と引き戻しの相違 | 302 | — | [`ANNS.ChapterII.Ringed.Origin.example_3_98_inverse`](../ANNS/ChapterII/RingedOrigin.lean#L80) |
| [II.3.99](THEOREM_INDEX.md#ii-3-99) | 逆像の完全性・加群の引き戻しと順像の随伴 | 303 | — | [`ANNS.ChapterII.Ringed.Modules.proposition_3_99_i`](../ANNS/ChapterII/RingedAdjunction.lean#L43) |
| [II.3.100](THEOREM_INDEX.md#ii-3-100) | 定義　高次順像と逆像開集合上のコホモロジー | 304 | — | [`ANNS.ChapterII.Ringed.Modules.definition_3_100`](../ANNS/ChapterII/HigherDirectImage.lean#L39) |
| [II.3.101](THEOREM_INDEX.md#ii-3-101) | Leray の五項完全列と4本の射の自然性 | 304 | — | [`ANNS.ChapterII.Ringed.Modules.proposition_3_101`](../ANNS/ChapterII/HigherDirectFiveTerms.lean#L47) |
| [II.3.102](THEOREM_INDEX.md#ii-3-102) | 非輪状分解による五項完全列の計算 | 308 | — | [`ANNS.ChapterII.Ringed.Modules.remark_3_102_resolution`](../ANNS/ChapterII/DirectFineResolution.lean#L56) |
| [II.3.103](THEOREM_INDEX.md#ii-3-103) | 定義　局所自由加群・階数と可逆加群 | 308 | — | [`ANNS.ChapterII.Ringed.Modules.definition_3_103`](../ANNS/ChapterII/RingedFree.lean#L43) |
| [II.3.104](THEOREM_INDEX.md#ii-3-104) | 単元の層と可逆加群の貼り合わせ | 310 | — | [`ANNS.ChapterII.Ringed.Descent.remark_3_104`](../ANNS/ChapterII/RingedPic.lean#L84) |
| [II.3.105](THEOREM_INDEX.md#ii-3-105) | 定義　テンソル積の層化と平坦加群 | 312 | — | [`ANNS.ChapterII.Ringed.Modules.definition_3_105`](../ANNS/ChapterII/RingedTensor.lean#L44) |
| [II.3.106](THEOREM_INDEX.md#ii-3-106) | 定義　加群の平坦性と平坦束の用語 | 312 | — | [`ANNS.ChapterII.Ringed.Modules.Flat`](../ANNS/ChapterII/RingedTensor.lean#L42) |
| [II.3.107](THEOREM_INDEX.md#ii-3-107) | 平坦性の下での引き戻しの完全性 | 312 | — | [`ANNS.ChapterII.Ringed.Modules.proposition_3_107_flat`](../ANNS/ChapterII/RingedComparison.lean#L72) |
| [II.3.108](THEOREM_INDEX.md#ii-3-108) | 連続・滑らかな複素ベクトル束の商写像の分裂 | 312 | — | [`ANNS.ChapterII.Ringed.BundleSections.proposition_3_108_i`](../ANNS/ChapterII/BundleSheafQuotient.lean#L40) |
| [II.3.109](THEOREM_INDEX.md#ii-3-109) | 平面領域とスキームの違い・大域切断環の非ネーター性 | 314 | — | [`ANNS.ChapterII.Ringed.Origin.remark_3_109`](../ANNS/ChapterII/SchemeDomain.lean#L50) |
| [II.3.110](THEOREM_INDEX.md#ii-3-110) | 点での逆像とファイバー・正則関数の芽の剰余写像 | 314 | — | [`ANNS.ChapterII.Ringed.Origin.remark_3_110`](../ANNS/ChapterII/SchemeDomain.lean#L89) |
| [II.3.111](THEOREM_INDEX.md#ii-3-111) | 定義　コンパクト集合に沿う有限 Leray 細分の共終条件 | 315 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.definition_3_111`](../ANNS/ChapterII/CompactLerayNeighborhoods.lean#L43) |
| [II.3.112](THEOREM_INDEX.md#ii-3-112) | コンパクト集合の近傍上のコホモロジーの帰納極限 | 315 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.theorem_3_112`](../ANNS/ChapterII/CompactNeighborhood.lean#L63) |
| [II.3.113](THEOREM_INDEX.md#ii-3-113) | 有限 Leray 条件を外した近傍比較・部分集合上の分離条件 | 315 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.remark_3_113`](../ANNS/ChapterII/CompactNeighborhood.lean#L77) |
| [II.3.114](THEOREM_INDEX.md#ii-3-114) | コンパクト集合の近くでの有限被覆の同時縮小 | 316 | — | [`ANNS.ChapterII.lemma_3_114`](../ANNS/ChapterII/FiniteTupleShrinking.lean#L21) |
| [II.3.115](THEOREM_INDEX.md#ii-3-115) | 有限 Čech データの近傍への延長と縮小による消滅 | 318 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Trace.lemma_3_115_i`](../ANNS/ChapterII/CompactTraceLift.lean#L48) |
| [II.3.116](THEOREM_INDEX.md#ii-3-116) | 有限被覆の多重共通部分を同時に制御する細分 | 321 | — | [`ANNS.ChapterII.OrderedCech.Comparison.lemma_3_116`](../ANNS/ChapterII/CompactTupleRefinement.lean#L35) |
| [II.3.117](THEOREM_INDEX.md#ii-3-117) | 平坦直線束の近傍への延長と縮小後の一意性 | 323 | — | [`ANNS.ChapterII.Transition.FlatClass.Extension.example_3_117`](../ANNS/ChapterII/FlatExtensionLines.lean#L45) |
| [II.3.118](THEOREM_INDEX.md#ii-3-118) | 可算な共終 Leray 被覆列とコンパクトな閉包 | 324 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.remark_3_118_local`](../ANNS/ChapterII/CompactFrechetLocal.lean#L172) |
| [II.3.119](THEOREM_INDEX.md#ii-3-119) | 射影極限と層コホモロジー・Mittag–Leffler 条件 | 325 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Towers.remark_3_119`](../ANNS/ChapterII/ProjectiveCechTransfer.lean#L68) |

## 章末問題

| ANNS | 内容 | 本文 | Appendix | 宣言の例 |
| --- | --- | ---: | ---: | --- |
| [II.Ex.1](THEOREM_INDEX.md#ii-ex-1) | 平面の ∂̄ 方程式と Dolbeault 完全列 | 328 | 880 | [`ANNS.ChapterII.CauchyOperator.exercise_II_1_i`](../ANNS/ChapterII/CauchyOperator.lean#L57) |
| [II.Ex.2](THEOREM_INDEX.md#ii-ex-2) | 環状域の正則指数列・接続射と巻数の負号 | 328 | 883 | [`ANNS.ChapterII.AnnularExponential.exercise_II_2_i_derived`](../ANNS/ChapterII/AnnulusBoundaryExercise.lean#L43) |
| [II.Ex.3](THEOREM_INDEX.md#ii-ex-3) | 細分の単射性・全射性の反例・Leray 被覆 | 329 | 886 | [`ANNS.ChapterII.OrderedCech.exercise_II_3_i`](../ANNS/ChapterII/CechRefinementInjective.lean#L66) |
