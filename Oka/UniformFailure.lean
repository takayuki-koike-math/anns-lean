module

public import Oka.UniformSupport

/-! Failure of one germ span to contain another is a closed analytic set. This applies simultaneously to all tests and all generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

variable (s : T → Sec M ⊤) {Z : Type} (v : Z → Sec M ⊤) (hM : Coherent R M)
include hM D a

theorem analytic_failure : AnalyticSubset A {p | ¬ spanOf c s p ≤ spanOf c v p} := by
  let w := project c v
  let t := fun i => action w ⊤ (s i)
  have h := coherent D c a t (quotient_coherent D c a v hM)
  suffices e : {p | ¬ spanOf c s p ≤ spanOf c v p} = moduleSupport (generated c t) by
    rw [e]
    exact support_analytic_thickening D a h
  ext p
  let _ := structureAt c M p
  apply not_iff_not.mp
  rw [mem_ofPred_eq,not_not,off_iff c t h.1]
  constructor
  · intro l i
    exact (ComplexStalk.morph_germ c w trivial (s i)).symm.trans
      ((project_zero c v p _).mpr (l (family_mem c s trivial i)))
  intro z
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (project_zero c v p _).mp ((ComplexStalk.morph_germ c w trivial (s i)).trans (z i))

theorem analytic_nonzero :
    AnalyticSubset A {p | ∃ t, ComplexStalk.germ c M
      (show p ∈ (⊤ : Opens X) from trivial) (s t) ≠ 0} := by
  have h := coherent D c a s hM
  convert support_analytic_thickening D a h using 1
  ext p
  apply not_iff_not.mp
  simp only [mem_ofPred_eq,not_exists,not_not,ne_eq,off_iff c s h.1]
end Oka.Grauert.Uniformity
