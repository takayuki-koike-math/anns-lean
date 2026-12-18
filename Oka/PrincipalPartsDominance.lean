module

public import Oka.PrincipalPartsTarget

/-! The entire set of relative Hilbert--Samuel functions of a proper support varies upper semicontinuously in the domination order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

def Dominated (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y z : Y) : Prop :=
  ∀ x ∈ moduleSupport M, f.base x = y →
    ∃ w ∈ moduleSupport M, f.base w = z ∧ relativeLength f M x ≤ relativeLength f M w

theorem refl (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) : Dominated f M y y :=
  fun x t e => ⟨x,t,e,le_rfl⟩

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem not_dominated (z : Y) : AnalyticSubset Y.A {y | ¬ Dominated f M y z} := by
  let P : (ℕ → ℕ) → Prop := fun b =>
    ¬ ∃ w ∈ moduleSupport M, f.base w = z ∧ b ≤ relativeLength f M w
  have p : Monotone P := by
    rintro a b l u ⟨x,v,e,g⟩
    exact u ⟨x,v,e,l.trans g⟩
  have e : {y | ¬ Dominated f M y z} = atTarget f M P 0 := by
    ext y
    rw [mem_ofPred_eq,target_zero]
    simp only [Dominated,P,not_forall,exists_prop]
  rw [e]
  exact at_target h m p 0

theorem dominates (y : Y) : AnalyticSubset Y.A {z | Dominated f M y z} := by
  let I := ↥(moduleSupport M ∩ Fiber f.base y)
  let P (x : I) (b : ℕ → ℕ) := relativeLength f M x.val ≤ b
  have e : {z | Dominated f M y z} = ⋂ x : I, atTarget f M (P x) 0 := by
    ext z
    rw [mem_ofPred_eq,mem_iInter]
    refine ⟨fun t x => (target_zero _ _ _ _).mpr (t x.val x.property.1 x.property.2),?_⟩
    intro t x a u
    exact (target_zero _ _ _ _).mp (t ⟨x,a,u⟩)
  rw [e]
  exact AnalyticSets.arbitrary Y.atlas _ (fun _ => at_target h m
    (fun _ _ l t => le_trans t l) 0)

theorem fibre_upper (y : Y) : ∀ᶠ z in 𝓝 y, Dominated f M z y := by
  have t : IsOpen {z | Dominated f M z y} := by
    simpa only [Set.compl_ofPred,not_not] using (not_dominated h m y).closed.isOpen_compl
  exact t.mem_nhds (refl f M y)
end Oka.Grauert.AnalyticSpace.PrincipalParts
