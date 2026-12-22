module

public import ANNSUedaBridge.FormalTowerRing

/-! # ANNS IV.6.1–4 and IV.6.15. Independence of the chosen exponents -/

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

open CategoryTheory Opposite
open scoped Classical
namespace FormalPrinciple.Change
namespace Tower
variable {A : Type} [CommRing A] {I D E : Ideal A} {k l m n : ℕ}

/-- No monotonicity or specific choice of the source index is required. -/
def Refines (I D : Ideal A) : Prop := ∀ m : ℕ, ∃ n : ℕ, I ^ (n+1) ≤ D ^ (m+1)

theorem any_level (s : Limit I) (h : I ^ (n+1) ≤ D ^ (m+1))
    (g : I ^ (k+1) ≤ D ^ (m+1)) :
    factor h (level I n s) = factor g (level I k s) := by
  rw [← compat s (le_max_left n k),← compat s (le_max_right n k)]
  exact (through _ h _).trans (through _ g _).symm

variable (h : Refines I D)
def at_level (m : ℕ) : Limit I →+* Jet D m :=
  (factor (h m).choose_spec).comp (level I (h m).choose)

theorem formula (s : Limit I) (g : I ^ (n+1) ≤ D ^ (m+1)) :
    at_level h m s = factor g (level I n s) :=
  any_level s (h m).choose_spec g

theorem compatible (s : Limit I) (v : l ≤ m) :
    lower D v (at_level h m s) = at_level h l s := by
  have b : D ^ (m+1) ≤ D ^ (l+1) := Ideal.pow_le_pow_right (Nat.succ_le_succ v)
  rw [formula h s (h m).choose_spec,formula h s ((h m).choose_spec.trans b)]
  exact through _ b _

end Tower
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
