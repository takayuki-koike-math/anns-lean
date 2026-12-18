module

public import Oka.DimensionVanishingPart

/-! The same cohomological bound holds on finite intersections in a family stable under binary union. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} R} {U V W T : Opens X} {K L E F : Set X} {n k : ℕ}
variable (J : InjectiveResolution M)

theorem finite {ι : Type} (P : Opens X → Prop)
    (pv : Above J V k)
    (exactP : ∀ W, P W → W ≤ V ∧ Above J W k)
    (stable : ∀ W T, P W → P T → P (W ⊔ T))
    (s : Finset ι) (Ω : ι → Opens X) (h : ∀ i ∈ s, P (Ω i)) :
    Above J (V ⊓ s.inf Ω) k := by
  induction s using Finset.induction_on generalizing Ω with
  | empty => simpa using pv
  | @insert a s ha ih =>
    have hp := h a (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ s, P (Ω i) := fun i j => h i (Finset.mem_insert_of_mem j)
    obtain ⟨le,hA⟩ := exactP _ hp
    have hB := ih Ω hs
    have hC : Above J (Ω a ⊔ (V ⊓ s.inf Ω)) k := by
      rw [sup_inf_left,sup_eq_right.mpr le,Finset.inf_sup_distrib_left]
      exact ih _ (fun i j => stable _ _ hp (hs i j))
    rw [Finset.inf_insert,← inf_assoc,inf_comm V,inf_assoc]
    exact fun n hn => exact_inter J (hA n hn) (hB n hn) (hC _ (by omega))
end Oka.Grauert.DimensionVanishing
