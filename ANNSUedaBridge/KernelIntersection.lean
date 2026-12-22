module

public import ANNSUedaBridge.KernelFinite
public import ANNSUedaBridge.JetFrameTower

/-! # ANNS IV.6.12. Formal kernels as intersections of all finite kernels. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard

open Line.GlobalJet

open scoped Line.GlobalJet

/-- The formal additive kernel, inside cohomology of the analytic germ sheaf. -/
def Kfor (C : Set X) : AddSubgroup (convergent C).HOne where
  carrier := {a | ∀ n,restriction C n a = 0}
  zero_mem' := fun n => map_zero (restriction C n)
  add_mem' ha hb n := by rw [map_add,ha n,hb n,add_zero]
  neg_mem' ha n := by rw [map_neg,ha n,neg_zero]

theorem mem_Kfor (x : (convergent C).HOne) :
    x ∈ Kfor C ↔ ∀ n,restriction C n x = 0 := Iff.rfl

theorem lower_restriction (x : (convergent C).HOne) (hm : m ≤ n) (h : restriction C n x = 0) :
    restriction C m x = 0 := by
  induction hm with
  | refl => exact h
  | @step n _ ih =>
    obtain ⟨ξ,hξ⟩ := (restriction_zero x).mp h
    exact ih ((restriction_zero x).mpr ⟨down C n ξ,(include_down ξ).trans hξ⟩)

theorem rho_formal (hf : ∀ n,FiniteDimensional ℂ (Space C n)) (L : Picard C) :
    L ∈ (rho C).ker ↔ ∀ n,L ∈ (restrictionH C n).ker := by
  refine Quotient.inductionOn L ?_
  intro A
  change rho C A.classOf = 1 ↔ ∀ n,restrictionH C n A.classOf = 1
  rw [rho_class]
  exact (Line.trivial_of_finite A.covers hf).symm.trans
    (forall_congr' (fun _ => (restriction_one A).symm))

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
