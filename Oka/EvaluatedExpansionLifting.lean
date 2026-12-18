module

public import Oka.EvaluatedExpansion
public import Oka.EvaluatedLiftingFinite

/-! Lifting a finite generating tuple and the coefficients is enough to lift the entire structure sheaf, including nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {D F : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {j : TopCat.of X ⟶ TopCat.of Y}
variable {U W : Opens X} {P Q : Opens Y} {V : Opens Z}
variable {σ : S ⟶ direct F j} {γ : D ⟶ F}
variable {B : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {u : B ⟶ direct S k}
variable {I : Type} [Fintype I] {s : I → Coeff S (pre k V)}

theorem Expansion.lifts_over (g : Expansion u V s)
    (a : ∀ i, ∃ t, part γ (pre j (pre k V)) t = pull σ _ (s i))
    (b : ∀ (L : Opens Z), L ≤ V → ∀ c : Coeff B L,
      ∃ t, part γ (pre j (pre k L)) t = pull σ _ (pull u L c)) :
    LiftsOver γ σ k V := by
  intro L i t z hz
  obtain ⟨H,l,h,c,d⟩ := g L i t z hz
  choose w hw using a
  choose r hr using fun i' => b H (l.trans i) (c i')
  let m := pre_le k (l.trans i)
  refine ⟨H,l,h,∑ q, r q * ρ D (pre_le j m) (w q),?_⟩
  rw [← d,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_mul,map_mul,hr,← part_res,hw,pull_res σ m]

theorem Expansion.lifts [T2Space Y] (g : Expansion u V s)
    (fin : FiniteOver k) (m : ∀ x, k (j x) ∈ V) (hi : ∀ U, Function.Injective (part γ U))
    (a : ∀ i, ∃ t, part γ (pre j (pre k V)) t = pull σ _ (s i))
    (b : ∀ (L : Opens Z), L ≤ V → ∀ c : Coeff B L,
      ∃ t, part γ (pre j (pre k L)) t = pull σ _ (pull u L c)) : Lifts γ σ :=
  (g.lifts_over a b).lifts fin m hi
end Oka.Grauert.Evaluated
