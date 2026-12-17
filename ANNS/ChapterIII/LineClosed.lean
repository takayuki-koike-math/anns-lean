module

public import ANNS.ChapterIII.RealChernForm

/-! # ANNS III.2.21. Normalized curvature and a real primitive for a metric change -/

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

def chernReal (U : Opens X) : L.RealForms U 2 := by
  refine ⟨fun a ↦ chernScale • h.lineTheta a.val,?_,?_⟩
  · intro a b ha hb e
    dsimp only
    rw [map_smul,h.lineTheta_change a b e]
  · intro a
    exact ⟨Submodule.smul_mem _ _ (total_mem (h.lineTheta_type a.val) rfl),
      normalized_real (h.lineTheta_bar a.val)⟩

theorem chernReal_apply (a : L.Inside U) :
    (h.chernReal U).val a =
      (Complex.I / (2 * (Real.pi : ℂ))) • ((h.Θ U).val a 0 0) := rfl

def realPrimitive (U : Opens X) : L.RealForms U 1 :=
  ⟨(h.dcPsi h' U).val,(h.dcPsi h' U).change,
    fun a ↦ ⟨dc_total (scalar_degree ((h.complex_psi h' U).read a)), h.dcPsi_real h' a⟩⟩

theorem realPrimitive_formula (a : L.Inside U) :
    d (direction a.val.domain) ((h.realPrimitive h' U).val a) =
      (h'.chernReal U).val a - (h.chernReal U).val a := by
  exact (h.formula_150 h' a).symm.trans (smul_sub chernScale _ _)

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
