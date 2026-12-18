module

public import Oka.UniformSections

/-! Near the centre, a single neighbourhood lies on the same side of every partition by disjoint opens covering a fixed open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {M N : SheafOfModules.{0} A.R}

theorem partition (A : Functions X) (d : Disjoint (V : Set X) (W : Set X)) :
    ∃ s : Coeff A.R (V ⊔ W), ρ A.R le_sup_left s = (0 : Coeff A.R V) ∧
      ρ A.R le_sup_right s = (1 : Coeff A.R W) := by
  let F := SheafOfModules.unit A.R
  obtain ⟨s,hs,ht⟩ := glue_two (U := V) (W := W) (under F)
    (0 : Coeff A.R V) (1 : Coeff A.R W)
    (empty_eq F (D := V ⊓ W) (fun _ k => disjoint_left.mp d k.1 k.2) _ _)
  exact ⟨s,hs,ht⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
include a

theorem same_side (hp : p ∈ U) :
    ∃ L : Opens X, L ≤ U ∧ p ∈ L ∧ ∀ V W : Opens X,
      Disjoint (V : Set X) (W : Set X) → U ≤ V ⊔ W → p ∈ V → L ≤ V := by
  obtain ⟨L,i,hl,e⟩ := functions a hp
  refine ⟨L,i,hl,fun V W d j hv x hx => ?_⟩
  obtain ⟨s,h,k⟩ := partition A d
  have hg : germ A.R hp (ρ A.R j s) = 0 := by
    rw [StalkRing.restrict,← StalkRing.restrict A.R le_sup_left hv,h,map_zero]
  rcases (show x ∈ V ∨ x ∈ W from j (i hx)) with h' | h'
  · exact h'
  have zero := congrArg (A.ev (⟨x,hx⟩ : L)) (e _ hg)
  have one := congrArg (A.ev (⟨x,h'⟩ : W)) k
  rw [A.res,A.res,map_zero] at zero
  rw [A.res,map_one] at one
  exact False.elim (zero_ne_one (zero.symm.trans one))
end Oka.Grauert.Uniformity
