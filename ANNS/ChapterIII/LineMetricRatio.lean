module

public import ANNS.ChapterIII.LineWeight

/-! # ANNS III.2.21. The quotient of two metrics, using all frame overlaps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

/-- Evaluated on the fiber. The auxiliary display does not enter the result. -/
def ratio (x : X) : ℝ :=
  let a := (L.displays_cover x).choose
  h'.lengthSq a x / h.lengthSq a x

theorem ratio_apply (ha : x ∈ a.base) :
    h.ratio h' x = h'.lengthSq a x / h.lengthSq a x := by
  let b := (L.displays_cover x).choose
  have hb : x ∈ b.base := (L.displays_cover x).choose_spec
  change h'.lengthSq b x / h.lengthSq b x = _
  rw [h'.lengthSq_change a b ha,h.lengthSq_change a b ha]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (coeff_ne a b ha hb)))

theorem ratio_pos (x : X) : 0 < h.ratio h' x := by
  obtain ⟨a,ha⟩ := L.displays_cover x
  rw [h.ratio_apply h' a ha]
  exact div_pos (h'.lengthSq_pos _ ha) (h.lengthSq_pos _ ha)

def ψ (x : X) := -Real.log (h.ratio h' x)

theorem psi_apply (ha : x ∈ a.base) :
    h.ψ h' x = h'.weight a x - h.weight a x := by
  rw [ψ,h.ratio_apply h' a ha,Real.log_div (h'.lengthSq_pos a ha).ne'
    (h.lengthSq_pos a ha).ne',weight,weight]
  ring

theorem psi_smooth (a : L.Display) : ContDiffOn ℝ ∞ (h.ψ h' ∘ a.e.symm) a.domain :=
  ((h'.smooth_weight a).sub (h.smooth_weight a)).congr
    (fun _ hz ↦ h.psi_apply h' a (a.from_domain hz))

theorem exp_psi (x : X) : Real.exp (-h.ψ h' x) = h.ratio h' x := by
  rw [ψ,neg_neg,Real.exp_log (h.ratio_pos h' x)]

theorem rescale (x : X) (u v : V x) :
    h'.form x u v = (Real.exp (-h.ψ h' x) : ℂ) * h.form x u v := by
  obtain ⟨a,ha⟩ := L.displays_cover x
  rw [h.exp_psi,h.ratio_apply h' a ha,h'.pair_line a ha,h.pair_line a ha,
    Complex.ofReal_div]
  have hn := Complex.ofReal_ne_zero.mpr (h.lengthSq_pos a ha).ne'
  field_simp

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
