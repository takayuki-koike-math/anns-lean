module

public import ANNS.ChapterIII.FrameDerivative

/-! # ANNS III.2.100. The realization of compactly supported tensors is a cochain map in every degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

theorem form_add (η ζ : Field (Test Ω) n) :
    form d (η + ζ) = form d η + form d ζ := by
  funext z
  simp [form]

theorem form_d (η : Field (Test Ω) n) :
    extDeriv (form d η) = form (d+1)
      (onTests Ω .hol η + onTests Ω .anti η) := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w =>
    funext x
    exact ContinuousAlternatingMap.ext (derivative_simple φ w x)
  | add u v hu hv =>
    rw [form_add,map_add,map_add,add_add_add_comm,form_add,← hu,← hv]
    funext z
    exact extDeriv_add ((smooth _).differentiable (by simp) z)
      ((smooth _).differentiable (by simp) z)

theorem support_form (η : Field (Test Ω) n) :
    HasCompactSupport (form d η) ∧ tsupport (form d η) ⊆ Ω := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w =>
    rw [form_simple]
    have ht : tsupport (fun x ↦ φ x • realize d w) ⊆ tsupport φ :=
      closure_mono fun z hz he ↦ hz (by change φ z • realize d w = 0; rw [he]; apply ContinuousAlternatingMap.ext; intro t; simp)
    exact ⟨φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) ht,
      ht.trans φ.tsupport_subset⟩
  | add u v hu hv =>
    rw [form_add]
    exact ⟨hu.1.add hv.1,(tsupport_add _ _).trans (union_subset hu.2 hv.2)⟩

end ANNS.ChapterIII.Bidegree.Frame
