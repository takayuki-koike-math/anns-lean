# ANNS III.1.11–17　複素 Hessian と実超曲面

[利用例](../Examples/LeviForms.lean) には、定義関数と接基底を両方取り替えた場合の符号数の比較、二変数での三次評価、一変数でのスカラー表示、Lie 括弧への適用を収めています。[番号索引](CHAPTER_III_LOOKUP.md) で主張から必要なファイルを引けます。

```lean
import ANNS.ChapterIII.LeviForms

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Defining ANNS.ChapterIII.Hypersurface

example {n : ℕ} {M : Set (H (n+1))} {x : H (n+1)}
    {ρ : H (n+1) → ℝ} (hr : Defines M 2 ρ x)
    (r : Fin n → ℝ) (he : IsEigenlist ρ x r) :
    ∃ U τ b Φ R, NormalForm M ρ x r U τ b Φ R :=
  lemma_1_14 hr he
```

固有値の列が未指定なら `lemma_1_14_exists` が列と座標をまとめて与えます。原文の次元を n とすると、この例では Lean 側の次元が `n+1`、最後の添字が `Fin.last n` です。

## 係数と実接空間

複素数値関数に対し、`Levi.hessian` の第 i, j 成分を ∂ᵢ∂̄ⱼ としています。式 (36) の Δ は mathlib のユークリッド Laplacian の符号を反転したものです。`Levi.formula_36` では I.8 の実直交基底を使い、上限ノルムの座標を一度 EuclideanSpace に移してから和を取ります。`Levi.ddc_vanish` と `Levi.ddc_harmonic` は実 C² の複素数値関数にも適用できます。

`Defines M k ρ x` は x ∈ M、近傍での実 Cᵏ 性、零集合の芽の一致、x での微分の非消滅です。`defines_of_chart` で実局所座標から作れます。逆に `coordinates` が ρ を第 1 座標にする局所座標を与えます。開集合上の関数を周囲の空間の関数で表し、仮定は対象点の近傍だけで課します。

`Hypersurface.tangent ρ x` は ∂ρ の複素核です。`formula_100` は実接空間の複素線形包と T¹⁰ の交わりを、`formula_101` は制限した複素 Hessian を、`formula_102` は v と Jv がともに実接方向であることを記述します。`local_identification` は共通の横断方向への射影を使い、近傍の各ファイバーと基点のファイバーの連続線形同型を与えます。周囲の座標で射影は基点とベクトルの両変数について Cᵏ であり、定義関数には Cᵏ⁺¹ を仮定します。

## Appendix と本論の対応

| 番号 | 証明の入口 | 内容 |
|---|---|---|
| III.1.12(i) | `Defining.mini_exercise_1_12_i`、`mini_exercise_1_12_smooth` | pp.893–895 の横断座標で積分し、C¹ または C∞ の因子を得る |
| III.1.12(ii)–(iii) | `Hypersurface.compare_near`、`Levi.formula_393` | 一つの開近傍上で dρ、∂ρ、接空間と Levi 形式を比較する。因子の正則性は C¹ で十分 |
| III.1.12(iv)–13 | `oriented_inertia`、`remark_1_13`、`remark_1_13_reverse` | 同じ側を負に取ると商が正。特性多項式の根の重複度を保って正負零を数える |
| III.1.14 | `lemma_1_14`、`Adapted.formula_103` | pp.346–350 の直交基底・正の伸縮率・二次多項式・逆座標・実グラフを同時に与える |
| III.1.15 | `remark_1_15` | ℂ で直接使える p + τuz + bz² の形と両余項 |
| III.1.16(i)–(ii) | `Bidegree.dc_evaluate`、`Bidegree.ddc_extDeriv`、`Cartesian.mini_exercise_1_16_ii` | pp.895–896 の係数を外積代数と実交代形式で照合し、mathlib の外微分と Lie 括弧で (107) を証明 |
| III.1.16(iii)–(iv) | `mini_exercise_1_16_iii`、`flat_iff_ddc`、`flat_iff_involutive_on` | pp.896–897 の w = u − iJ(u) の成分は 2u。二変数のペアリングから消滅条件を得て対合性と比較 |
| III.1.17 | `remark_1_17`、`integral_leaf` | 一変数では複素接空間は零。接分布に従う連結なパラメータ付きの葉は一点に写る |

### 正規形の証明方法

`IsEigenlist` はすべての正規直交基底で数えた固有値の多重集合との一致を含みます。`prescribed_frame` で列の順番を指定できます。正規化後の関数の二次項は実二階微分で計算します。原文の (104)–(106) の展開と同じ二次係数を得るため、接方向の二次項を先に残し、実法線を含む項を倍にしてから純正則部分を取り出します。`Adapted.Q_real` の等式と `Adapted.equation_second` で補正後に残る項を検算できます。

陰関数定理を二次補正後に適用し、グラフ関数から固有値による二次式を引きます。差の 0、1、2 階の微分がすべて消えるので、線分上の平均値評価から `o(sizeSq)` を得ます。ρ が C³ なら同じ差に対して `O(sizeSq ^ (3/2 : ℝ))` を得ます。`sizeSq` は接複素座標の絶対値二乗和と最後の実部の二乗の和です。

### 対合性の仮定

`Horizontal` は M に沿った近傍での条件です。局所座標上の切断は `Defining.extend_from_chart` で延長できます。延長によらず Lie 括弧が同じになることを `bracket_congr` で示し、任意の値をもつ切断を `horizontal_extension` で構成します。`flat_C2` は実 C² の定義関数と C¹ の切断に対応します。

この範囲に追加の公理はありません。III.1.16 の後の一般次元の Frobenius 定理による葉層の存在は、この証明群の仮定にも結論にも入れていません。[公理検査](../Verification/LeviFormsAudit.lean) は積分による商、スペクトル定理を使う接基底、逆関数定理、二つの余項評価、外微分と対合性の証明の実際の参照先も検査します。
