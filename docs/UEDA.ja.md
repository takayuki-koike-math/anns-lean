# 複素曲面内の滑らかな曲線に対する上田理論

[English](UEDA.md) · [定理索引](THEOREM_INDEX.md) · [検証記録](VERIFICATION.md) · [楕円曲線の懸垂と上田型](SUSPENSION.ja.md)

$X$ を Hausdorff な複素曲面、$C$ をその中の滑らかなコンパクト連結複素曲線とします。
無限型の線形化には [IV.8.13](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=698)、
正の有限型における多重劣調和関数の存在と定数性には
[V.4.6](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746) を使います。

```lean
import ANNS.Ueda

#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.theorem_6_15
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.proposition_2_23

#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.corollary_6_14
#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.surface_formal_principle
#check ANNS.ChapterIV.SmoothCurve.theorem_8_13
#check ANNS.ChapterV.theorem_4_6
#check ANNS.ChapterV.theorem_4_6_normalized
#check ANNS.ChapterV.theorem_4_6_little_o
```

## IV.6.4–5　形式単元と上田の可逆層

[IV.2.1・4・20–21](JET_LIMIT.ja.md) では有限ジェット層の逆極限を構成し、二変数の正則関数から、茎を取る操作がこの逆極限を保たない例を導きます。

[IV.6.4 と IV.2.22](ADIC_GERMS.ja.md) では、すべての有限段で正則な単元に持ち上がっても、全段を一度に実現する芽が存在しない例を扱います。[IV.6.5](../Examples/UedaComparison.lean) は、コンパクトな中心への制限がユニタリ平坦な直線束に、平坦延長の双対をテンソルして上田の可逆層を作ります。その類が零になることと、近傍を縮めると元の直線束がユニタリ平坦になることは同値です。

## IV.6.15　強 1 凸複素多様体の例外集合

[IV.6.15](FORMAL_PRINCIPLE.ja.md) は、例外集合に沿って形式的に自明な正則直線束が、近傍を縮めると正則に自明になることを任意次元で示します。IV.2.23 の定義イデアルによらない完備化、IV.6.1–4 の形式原理の定義と同型の比較、IV.3.2–3・7 の次数0と1の係数表示も同じ案内にまとめています。

## IV.3・IV.6　直線束の形式原理

ユニタリ平坦正則直線束 $F$ の全空間で、零切断 $Z$ に沿って考えます。**直線束の形式原理**（FPLB）とは、$Z$ の近傍上の正則直線束が $Z$ に沿って形式的に自明ならば、近傍を縮めて正則に自明になることです。

- [IV.6.14 の判定表](ELLIPTIC_LINE.ja.md)では底空間を楕円曲線とします。$F$ が有限位数なら FPLB が成立します。無限位数なら、$F$ のべきが自明な束に近づく速さを測る量 $\alpha(F)$ が正のとき、かつそのときに限り成立します。
- [IV.3.4 と式 (288)](JET_SERIES.ja.md)では、解析的な芽の $H^1$ から形式的な $H^1$ への制限を調べます。有限位数の場合、この写像は単射で、像は稠密な真部分空間です。したがって FPLB が成立しても、すべての形式的な類が解析的な芽から来るとは限りません。
- [IV.3.5–6、IV.3.8–9 と式 (289)](FLAT_BOUNDS.ja.md)では、任意の種数のコンパクト連結 Riemann 面上で、Čech 方程式の最良定数の増大から FPLB を判定します。

いずれも平面領域を座標とする有限な良い被覆に関して $F$ の表示を与えます。楕円曲線についての定理では標準束の自明性も仮定します。これら6項目は、底空間、束の階数、被覆などの仮定を明示した部分形式化です。

## IV.8.13　線形化

**形式化した範囲は、曲面内の曲線の場合です。** 講義ノートの一般の定理には、
中心の次元や余次元が 2 以上の場合も含まれています。

局所定数のユニタリな遷移係数を指定した[局所定義関数系](../ANNSUeda/Order.lean) `A` をとります。
位数 $m$ とは、重なりの各点で遷移係数をかけて比べた定義関数の差が $I_C^{m+1}$ に入ることです。
`A.Order 1` と `A.Infinite` を仮定します。後者では、一次部分と遷移係数を保ちつつ、
位数ごとに別の細分をとれます。位数 1 の系を固定すると、
[`System.infinite_iff`](../ANNSUeda/GaugeSystem.lean) により `InfiniteType C` からこの条件が従います。

[`theorem_8_13`](../ANNSUeda/Theorem813.lean) は、さらに `Criterion` を使います。
[モノドロミー](../ANNSUeda/Monodromy.lean) の像が有限であるか、
法束の類が [Picard 群のユークリッド型距離](../ANNSUeda/PicardMetric.lean) に関する
[ディオファントス条件](../ANNSUeda/Diophantine.lean) を満たすという仮定です。
結論は、細分上の線形な定義関数系の存在と $C$ を一枚の葉とする[葉層](../ANNSUeda/Foliation.lean)の存在です。
法束が有限位数のときは、次のように `torsion_criterion` を使えます。

```lean
import ANNSUeda.Theorem813

open ANNS.ChapterIV.SmoothCurve
open scoped Topology Manifold ContDiff

example {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}
    (hs : Smooth C) (hc : IsCompact C) (hk : IsConnected C)
    {J : Type} {Ω : Set X} {A : System C J Ω}
    (ha : A.Order 1) (hi : A.Infinite) (ht : Torsion hs hc) :
    A.Linearizes :=
  (theorem_8_13 hs hc hk ha hi (torsion_criterion hs hc hk ha ht)).1
```

## V.4.6　存在と定数性

[アフィン直線束の無限遠切断](JETS_AND_AFFINE.ja.md#affine)は、V.4.10 の底が曲線の場合に有限型 1 となります。`Ruled.affine_and_ueda` はこのことを示し、同じ半径で V.4.6 と V.4.10 を適用します。

[`FiniteType C m`](../ANNSUeda/Order.lean) は、$m>0$ で、位数 $m$ の系が存在し、位数 $m+1$ の系が
存在しないことを表します。[`theorem_4_6`](../ANNSUedaBridge/Theorem46.lean) は、
局所的に定義関数の絶対値と滑らかな正の関数の積で表せる[半径](../ANNSUeda/ChapterV/MetricRadius.lean)
$r$ も与えます。

* 各 $a>m$ に対し、$C$ の穿孔近傍で滑らかかつ強多重劣調和で、$r^{-a}$ の正定数倍で
  上下から評価できる関数が存在します。増大度の評価は $C$ に近づくときのもので、
  近傍の外側の境界における挙動は指定していません。
* ある $0<b<m$ に対して、$C$ に近づくときに多重劣調和関数 $u$ が $u=o(r^{-b})$ を満たすとします。
  このとき穿孔近傍を縮めると $u$ は全体で一つの定数になります。
  [`theorem_4_6_little_o`](../ANNSUedaBridge/LittleO.lean) には mathlib の `=o` を直接渡せます。
  `theorem_4_6_extended` では両側からの評価のもとで `WithBot ℝ` 値も扱います。

$a=2m$ では、[`theorem_4_6_normalized`](../ANNSUedaBridge/Theorem46.lean) が
**同一の関数** $\varphi$ について Levi 形式の正定値性と局所表示 $\varphi=|w|^{-2m}h$ を与えます。
ここで $w$ は選んだ局所定義関数で、$h$ は $C$ を越えて滑らかで正に延び、$h|_C=1$ を満たします。
[`Strong` と `NormalizedAt` の定義](../ANNSUeda/ChapterV/SurfaceGrowth.lean)も参照してください。

```lean
import ANNSUedaBridge.LittleO

open ANNS.ChapterIV.SmoothCurve ANNS.ChapterV
open scoped Topology Manifold ContDiff

example {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {m : ℕ}
    (hs : Smooth C) (hc : IsCompact C) (hk : IsConnected C) (hf : FiniteType C m) :
    ∃ (V : Set X) (φ : X → ℝ), IsOpen V ∧ C ⊆ V ∧ Strong (V \ C) φ ∧ NormalizedAt C m φ :=
  theorem_4_6_normalized hs hc hk hf
```

IV.8.13 と V.4.6 は、明記した幾何学的・解析的仮定のもとで、外部定理を別途引数として渡す必要はありません。
プロジェクトのほかの箇所に残る入力は[仮定一覧](ASSUMPTIONS.md)にあります。
Lean が検査するのは形式化した命題の証明で、講義ノートの記述との対応は別途吟味が必要です。

[出典と依存関係](UEDA_SOURCES.md)
