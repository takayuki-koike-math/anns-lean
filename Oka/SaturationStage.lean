module

public import Oka.SaturationSequence

/-! For one section, all bounds on the least local stage can be tested on a single closed discrete set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable (s : Sec M ⊤) (F : ℕ → Submodule (Coeff S ⊤) (Sec M ⊤)) (m : Monotone F)
variable (b : Atlas B) (hM : Coherent S M)

abbrev Occurs (s : Sec M ⊤) (F : ℕ → Submodule (Coeff S ⊤) (Sec M ⊤)) (y : Y) (n : ℕ) :=
  atPoint c M y s ∈ localSpan c (F n) y

variable (h : s ∈ saturate (⨆ n, F n))
include D c m b hM h

def stage (p : Y) := Nat.find (exists_stage D c s F m b hM h p)

theorem stage_le (p : Y) (n : ℕ) :
    stage D c s F m b hM h p ≤ n ↔ Occurs c s F p n := by
  let t := exists_stage D c s F m b hM h p
  exact ⟨fun l => local_mono c (m l) p (Nat.find_spec t),fun k => Nat.find_min' t k⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem jump (n : ℕ) :
    AnalyticSubset B {p | n < stage D c s F m b hM h p} := by
  convert outside D c (F n) s b hM using 1
  ext p
  rw [mem_ofPred_eq,mem_ofPred_eq,← not_le,stage_le]

theorem upper (p : Y) :
    ∀ᶠ y in 𝓝 p, stage D c s F m b hM h y ≤ stage D c s F m b hM h p := by
  simp_rw [stage_le]
  exact inside D c _ s b hM p (Nat.find_spec (exists_stage D c s F m b hM h p))

theorem selection :
    ∃ E : Set Y, Remmert.Isolated E ∧ ∀ n : ℕ,
      (∀ y : E, Occurs c s F y.val n) ↔ s ∈ saturate (F n) := by
  obtain ⟨E,d,u⟩ := Nullstellensatz.detecting_set _ (upper D c s F m b hM h)
  refine ⟨E,d,fun n => ?_⟩
  rw [mem D c _ b hM]
  simpa only [stage_le,Occurs] using u n
end Oka.Grauert.Saturation
