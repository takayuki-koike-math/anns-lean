module

public import ANNS.ChapterIII.KazamaScalarEvaluation
public import ANNS.ChapterIII.BundleBaseChange

/-! # ANNS III.2.203. The scalar Dolbeault kernel and the ring of functions on an open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open scoped ContDiff TensorProduct
open Filter Set
variable {x : X} {f g : X → ℂ}

open ANNS.ChapterII.Ringed.Descent.Frame
variable {v : Sections A U 0 0}

theorem kernel_rep (s : sec (line A).sheaf U) :
    Represents ((line A).sectionKernel U s).val
      (Atlas.extend (A := A) (ProductBundle.coefficient A U s)) := by
  intro a ha x hx
  have e := (line A).sectionKernel_eval ((line A).fromSheaf U s) (standard a) hx (ha hx) 0
  rw [Form.point_eq _ (standard a) ha hx] at e
  have eq : Atlas.extend (A := A) (ProductBundle.coefficient A U s) x =
      (line A).predicate.ev s ⟨x,ha hx⟩ 0 :=
    (Atlas.extend_eq _ ⟨x,ha hx⟩).trans (ProductBundle.coefficient_apply s _)
  rw [eq,unitForm_apply]
  refine e.trans ?_
  change ((line A).localFrame ()).read x ((line A).predicate.ev s ⟨x,ha hx⟩) 0 •
      (1 : Bidegree.Alg a.dim) = _
  rw [(line A).read_localFrame (i := ()) (show x ∈ (line A).U () from trivial),
    ProductBundle.read]
  rfl

theorem hol_of_closed (hv : anti v = 0) :
    ∃ s : A.Ring U, Represents v (Atlas.extend s) := by
  obtain ⟨s,hs⟩ := ((line A).sectionKernel U).surjective ⟨v,hv⟩
  refine ⟨ProductBundle.coefficient A U s,?_⟩
  have h := kernel_rep (A := A) (U := U) s
  rw [hs] at h
  exact h

theorem closed_of_hol (s : A.Ring U) :
    ∃ v : Sections A U 0 0, Represents v (Atlas.extend s) ∧ anti v = 0 := by
  obtain ⟨t,ht⟩ := (ProductBundle.coefficient A U).surjective s
  refine ⟨_,?_,((line A).sectionKernel U t).property⟩
  have e := kernel_rep (A := A) (U := U) t
  rw [ht] at e
  exact e

end ANNS.ChapterIII.Kazama.Potentials
