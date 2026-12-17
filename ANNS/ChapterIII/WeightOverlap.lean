module

public import ANNS.ChapterIII.LinePatching

/-! # ANNS III.2.21. Pluriharmonic logarithmic change on overlaps -/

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

def logTransition (e : a.base ≤ b.base) :=
  h.φ a - (a.substitution b e).scalarMap (h.φ b)

theorem logTransition_apply (e : a.base ≤ b.base) (z : a.domain) :
    (h.logTransition a b e).val z =
      (Real.log (‖a.coefficient b 0 0 (a.e.symm z)‖ ^ 2) : ℂ) := by
  have ha := a.from_domain z.property
  rw [logTransition,Submodule.coe_sub,Pi.sub_apply,h.phi_apply,
    (a.substitution b e).scalarMap_apply _ z.property,
    h.phi_apply b ⟨_,(a.substitution b e).2 z.property⟩]
  change (h.weight a (a.e.symm z) : ℂ) - h.weight b (b.e.symm (b.e (a.e.symm z))) = _
  rw [b.e.left_inv (b.source (e ha)),h.weight_change a b ha (e ha),Complex.ofReal_sub,
    sub_sub_cancel]

theorem logTransition_independent (e : a.base ≤ b.base) :
    h.logTransition a b e = h'.logTransition a b e :=
  scalar_ext fun z hz ↦ (h.logTransition_apply a b e ⟨z,hz⟩).trans
    (h'.logTransition_apply a b e ⟨z,hz⟩).symm

theorem logTransition_harmonic (e : a.base ≤ b.base) :
    onForms a.domain .hol (onForms a.domain .anti
      (scalar a.domain (h.logTransition a b e))) = 0 := by
  have he (s : Side) (v : Local b.domain) :
      onForms a.domain s (pull (a.substitution b e) v) =
        pull (a.substitution b e) (onForms b.domain s v) :=
    ((a.substitution b e).formula_125 s v).symm
  rw [logTransition,map_sub,← pull_scalar,map_sub,map_sub,he,he]
  exact sub_eq_zero.mpr ((h.lineTheta_partial a).symm.trans
    ((h.lineTheta_change a b e).trans (congrArg (pull _) (h.lineTheta_partial b))))

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
