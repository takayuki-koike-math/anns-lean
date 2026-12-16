module

public import ANNS.ChapterII.GeometricDescentMatrixSections

/-! # ANNS II.3.103. Continuous GLᵣ-valued functions are matrices of continuous sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

theorem entries_continuous (a : S → Matrix (Fin r) (Fin r) ℂ) (h : ContinuousOn a U) :
    entries (Functions.continuous S) U a := by
  intro i j x hx
  have e : Continuous (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) :=
    continuous_id.matrix_elem _ _
  exact e.continuousAt.comp (h.continuousAt (U.isOpen.mem_nhds hx))

theorem regular_continuous (f : S → ComplexGL r) (h : ContinuousOn f U) :
    RegularGL (Functions.continuous S) U f := by
  exact ⟨entries_continuous _ (Units.continuous_val.comp_continuousOn h),
    entries_continuous _ (Units.continuous_val.comp_continuousOn h.inv)⟩

def ofContinuous (f : S → ComplexGL r) (h : ContinuousOn f U) :
    GLr (X := space (Functions.continuous S)) r U :=
  sectionGL _ U f (regular_continuous f h)

theorem ofContinuous_value (f : S → ComplexGL r) (h : ContinuousOn f U) (x : U) :
    evaluate (Functions.continuous S) x (ofContinuous f h) = f x.val :=
  sectionGL_value _ _ _

theorem ofContinuous_evaluateOn (g : GLr (X := space (Functions.continuous S)) r U) :
    ofContinuous (evaluateOn _ g) (continuousOn_evaluateOn g) = g := by
  apply evaluate_ext
  intro x
  rw [ofContinuous_value,evaluateOn_mem _ x.property]

theorem continuous_iff (f : S → ComplexGL r) :
    ContinuousOn f U ↔ RegularGL (Functions.continuous S) U f := by
  refine ⟨regular_continuous _,fun h ↦ ?_⟩
  let g := sectionGL _ _ f h
  apply (continuousOn_evaluateOn g).congr
  intro x hx
  rw [evaluateOn_mem _ hx]
  exact (sectionGL_value _ h ⟨x,hx⟩).symm

end ANNS.ChapterII.Ringed.GeometricDescent
