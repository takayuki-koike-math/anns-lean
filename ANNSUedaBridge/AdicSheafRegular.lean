module

public import ANNSUedaBridge.AdicSheafPredicate

/-! # ANNS IV.6.1–4 and IV.6.15. Transfer of the representability condition, without compactness -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace Model

/-- One power suffices in a neighborhood of each point. No compactness or
global uniform bound is needed. -/
def Finer (J D : DefiningIdeal R) : Prop :=
  ∀ x : R.space, ∃ n : ℕ, ∀ᶠ y in 𝓝 x,(J.atPoint y)^n ≤ D.atPoint y

variable (q : Finer J D)

include q in
theorem power (x : R.space) (n : ℕ) :
    ∃ m : ℕ, ∀ᶠ y in 𝓝 x, (J.atPoint y)^(m+1) ≤ (D.atPoint y)^(n+1) := by
  obtain ⟨k,t⟩ := q x
  refine ⟨k*(n+1),?_⟩
  filter_upwards [t] with y hy
  apply (Ideal.pow_le_pow_right (Nat.le_succ _)).trans
  rw [pow_mul]
  exact pow_le_pow_left' hy _

include q in
theorem refines (x : R.space) : Refines (J.atPoint x) (D.atPoint x) := by
  intro n
  obtain ⟨m,h⟩ := power q x n
  exact ⟨m,h.self_of_nhds⟩

include q in
theorem valid {f : Family J U} (h : Regular J f) :
    Regular D (U:=U) (fun p => changeRing (refines q p.val.val) (f p)) := by
  intro p n
  obtain ⟨m,t⟩ := power q p.val.val n
  obtain ⟨B,s,b,r⟩ := h p m
  refine ⟨B,s,b,?_⟩
  have v := (continuous_subtypeVal.continuousAt (x:=p.val)).eventually t
  filter_upwards [v,r] with y a d
  intro k l
  rw [project _ _ a,d k l]
  rfl

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
