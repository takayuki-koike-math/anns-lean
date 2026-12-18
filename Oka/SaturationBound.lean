module

public import Oka.SaturationInterpolation

/-! A locally finite bound for containment of a prescribed submodule in an increasing union after saturation. -/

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
variable (u : P ≤ saturate (⨆ n, F n))

include D m b hM u

theorem bound_at (p : Y) : ∃ n : ℕ, localSpan c P p ≤ localSpan c (F n) p := by
  let _ := structureAt c M p
  have k : Monotone (fun i => localSpan c (F i) p) := fun _ _ l => local_mono c (m l) p
  have e (t : P) : ∃ n : ℕ, atPoint c M p t.val ∈ localSpan c (F n) p := by
    have w := (mem D c _ b hM _).mp (u t.property) p
    rw [local_join D c b hM F p] at w
    exact (Submodule.mem_iSup_of_directed _ k.directed_le).mp w
  obtain ⟨G,r⟩ := Uniformity.finite_at D c b hM (family P) (show p ∈ (⊤ : Opens Y) from trivial)
  choose n hn using e
  refine ⟨G.sup n,?_⟩
  rw [localSpan,Uniformity.spanOf,r]
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact (k (Finset.le_sup t.property)) (hn t.val)

include c

def firstIndex (p : Y) := Nat.find (bound_at D c P F m b hM u p)

theorem firstIndex_le (p : Y) (n : ℕ) :
    firstIndex D c P F m b hM u p ≤ n ↔ localSpan c P p ≤ localSpan c (F n) p := by
  let t := bound_at D c P F m b hM u p
  exact ⟨fun h => (Nat.find_spec t).trans (local_mono c (m h) p),fun h => Nat.find_min' t h⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem bound_upper (p : Y) :
    ∀ᶠ y in 𝓝 p, firstIndex D c P F m b hM u y ≤ firstIndex D c P F m b hM u p := by
  simp_rw [firstIndex_le]
  exact (Uniformity.inclusion_open D c b (family P) hM _).mem_nhds
    (Nat.find_spec (bound_at D c P F m b hM u p))

theorem bound_jump (n : ℕ) :
    AnalyticSubset B {y | n < firstIndex D c P F m b hM u y} := by
  simp_rw [← not_le,firstIndex_le]
  exact Uniformity.analytic_failure D c b _ _ hM
end Oka.Grauert.Saturation
