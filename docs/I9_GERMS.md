# Chapter I §9 の実装範囲

v0.49.0 で全 7 項目が証明済みになりました。本文 pp.199–203、Appendix pp.853–861 に対応する宣言は、プロジェクトのルートで `python3 scripts/lookup.py I.9.6 --lean` のように検索できます。[Chapter I の範囲](CHAPTER_I.md)も参照してください。

## I.9.2　芽と冪級数

ANNS v1.2 本文 p.199、Appendix pp.853–854 に対応します。[使用例](../Examples/HolomorphicGerms.lean)は次の import で実行できます。

```lean
import ANNS.ChapterI.GermOrder

#check ANNS.HolomorphicGerm.mini_exercise_9_2_i
#check ANNS.HolomorphicGerm.variable_to_coordinate
#check ANNS.HolomorphicGerm.mini_exercise_9_2_ii
#check ANNS.HolomorphicGerm.order_germ
#check ANNS.HolomorphicGerm.order_taylor
```

* `Stalk h` は指定された領域 U の中の開近傍と正則関数の組を、より小さい開近傍上での一致で割った環です。Lean では関数を全平面上に置き、正則性と等式の要件を近傍に限ります。`mk_eq` が本文の同値関係です。`mk_plus` と `mk_times` は共通領域での和と積を与えます。
* `O c` は mathlib の `Filter.Germ` の部分環です。`stalkEquiv h` によって開近傍の選択に依存しなくなります。
* `convergent` は形式冪級数環の部分環です。`mem_convergent` と `convergence_iff` を続けて使うと、ある正の半径の円板上での級数の収束に書き換えられます。`evaluation` は逆写像が実際の級数和の芽であることを示します。
* `mini_exercise_9_2_ii` は零イデアルを別に扱い、非零イデアルに対して生成元の指数が一意な自然数になることを主張します。指数 0 の場合が単位イデアルです。離散付値環の加法的付値、解析的な消滅次数と形式冪級数の位数が一致し、零元には無限大を割り当てます。

## I.9.3　片側有界な調和関数

[PositiveHarmonic](../ANNS/ChapterI/PositiveHarmonic.lean) は Appendix p.854 の調和共役を用いる解法です。全平面で調和な h を整関数 F の実部と書き、下界 b があれば exp(−F) の絶対値が exp(−b) 以下になることに Liouville の定理を適用します。最後に実指数関数の単射性から h が定数であることを得ます。[使用例](../Examples/OneSidedLiouville.lean)には正値と一般の下界の両方があります。

## I.9.4　局所可積分性と式 (57)

[SubmeanL1](../ANNS/ChapterI/SubmeanL1.lean) と [利用例](../Examples/SubharmonicMeans.lean)に対応します。以下の宣言の名前空間は `ANNS.OneVariable` です。

* `lemma_I_9_4` は開かつ前連結な U と、少なくとも一点で有限な劣調和関数 u から、局所可積分性、ほとんど至る所での有限性、極集合の内部が空であることを得ます。実数値関数 `realPart u` は −∞ での値を 0 に置きます。この置き換えとともに例外集合が零集合であることを証明します。
* 局所的な円周平均不等式を、調和関数との比較で U に含まれる任意の閉円板へ延長します。極座標積分から切断版 `formula_57_clip` を得て、中心で有限な場合は単調収束によって切断を外します。`formula_57` には円板の面積 πr² が明示されています。
* 有限値を取る点の閉包が U 全体を覆うことを先に示し、極を中心とする場合にも近くの有限点を中心とする円板から局所可積分性を移します。

## I.9.5　対数特異点・零因子・Lelong–Poincaré 公式

[使用例](../Examples/DivisorCurrent.lean)には次の二つの結果があります。

* `ANNS.OneVariable.mini_exercise_9_5_subharmonic` は log |f|² の劣調和性を示します。関数値に `WithBot ℝ` を使い、零点では −∞ を取ります。`SubharmonicOn` の平均値不等式は、下限 b で切った関数 max(b,u) の円周平均がすべての実数 b に対して u(c) 以上という形で記述します。各切断の円周可積分性も証明しています。
* `ANNS.OneVariable.divisorCurrent` はコンパクト台を持つ滑らかな複素数値テスト関数に作用します。連結な開集合で恒等的には消えない f に対して、各固定コンパクト集合上の有限個の零点での評価を位数付きで足します。台を固定した各段階の連続性から、mathlib の `TestFunction.limitCLM` で全空間上の連続線形汎関数を得ます。

`log_local_form` は穿孔近傍で対数特異項を調和な項から分離します。[式 (58) の等式](../ANNS/ChapterI/LelongPoincare.lean)と [利用例](../Examples/LelongPoincare.lean)は次の通りです。

```lean
import ANNS.ChapterI.LelongPoincare
open ANNS.OneVariable TopologicalSpace

example {Ω : Opens ℂ} {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticOnNhd ℂ f Ω) (hΩ : IsConnected (Ω : Set ℂ))
    (hp : p ∈ Ω) (hn : f p ≠ 0) :
    lelongPoincare Ω f = divisorCurrent hf hΩ hp hn :=
  mini_exercise_9_5 hf hΩ hp hn
```

`AnalyticOnNhd` は開集合上での正則性を表します。`p` は恒等的には零でないことの証人です。テスト関数の Wirtinger 微分の合成が Δ/4 に等しいことを示し、dz ∧ dż = −2i dx ∧ dy の約束で i∂∂̄ を Δ/2 に移します。Appendix pp.855–856 と同じく局所因数分解と調和項への帰着を使います。基本解の計算には滑らかな正則化を用いました。正則化した log |z−c|² の Laplacian の全質量は 4π で、テスト関数に作用させて極限を取ると 4πφ(c) になります。これが `Radial.fundamental_solution` です。最後に台に含まれる有限個の零点の寄与を取り出し、強双対上の等式にします。

## I.9.6　劣調和代表元とカレントの半正値性

[実数値の場合](../ANNS/ChapterI/SubharmonicCriterion.lean)、[ほとんど至る所で実数値の場合](../ANNS/ChapterI/ComplexPositiveTests.lean)、[型を明示した利用例](../Examples/PositiveSubharmonic.lean)を参照してください。

| 宣言 | 適用範囲 |
| --- | --- |
| `mini_exercise_9_6` | 局所可積分な実関数に対し、劣調和代表元の存在と半正値性が同値 |
| `mini_exercise_9_6_unique` | ほとんど至る所で等しい二つの劣調和関数は開集合上の全点で一致 |
| `mini_exercise_9_6_existsUnique` | Ω の外での取り方を除いた一意存在 |
| `mini_exercise_9_6_complex` | 複素関数の虚部が Ω 上ほとんど至る所 0 なら、劣調和代表元の一意存在と全非負複素テストでの半正値性が同値 |

Appendix pp.856–858 の正則化と平均の議論に沿い、I.9.5 の正則化した対数の差を非負テスト関数に使います。半正値性から滑らかな環状平均がスケールに関し単調になります。その下限 `Radial.precise` が上半連続であること、Lebesgue 微分定理から元の関数にほとんど至る所で一致すること、さらに円周平均不等式を満たすことを示します。逆向きには円周平均の単調性と Fubini の定理、部分積分、近似恒等作用素を用います。開集合に連結性の仮定は不要です。

## I.9.7　Poisson 核と一様上界

[利用例](../Examples/SubharmonicMeans.lean)には両小問のコードがあります。Appendix pp.858–861 と結論を照合し、Lean では次の証明を用いました。

1. [mini_exercise_9_7_integral](../ANNS/ChapterI/SubmeanBoundary.lean) は本文と同じ Poisson 核 (λ²−|z₀|²)/|z−z₀|² での平均不等式です。円板内のどこかで有限なら、評価点が極でも適用できます。境界での零測度の例外集合と重み付き可積分性も結論に含まれます。恒等的に −∞ の場合も含む任意の下側切断には `mini_exercise_9_7_i` が使えます。証明では Herglotz–Riesz 積分を用い、境界上の連続な優関数に対する比較から極限を取ります。
2. [mini_exercise_9_7_sup](../ANNS/ChapterI/SubmeanSupremum.lean) は `ℕ+` で添字付けた列と開円板上の `sSup` による本文どおりの主張です。A と α の間の高さを超える部分の積分が優収束により 0 に近づきます。内側の各点に同じ半径の円板を置いて式 (57) を使うと、単一の N が得られます。自然数添字と点ごとの評価を使う `mini_exercise_9_7_ii` は内側の閉円板まで成立します。
