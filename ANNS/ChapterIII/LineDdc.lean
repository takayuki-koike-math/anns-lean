module

public import ANNS.ChapterIII.LineRescaling
public import ANNS.ChapterIII.LinePatching

/-! # ANNS III.2.21. The difference of line curvatures has a global real primitive -/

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

def psiForm (U : Opens X) := (h.complex_psi h' U).form

theorem psiForm_val (a : L.Inside U) :
    (h.psiForm h' U).val a = h'.localWeight a.val - h.localWeight a.val := by
  change scalar a.val.domain ((h.complex_psi h' U).read a) = _
  rw [h.psi_formula h',map_sub]
  rfl

theorem formula_150 (a : L.Inside U) :
    (Complex.I / (2 * (Real.pi : ℂ))) •
        ((h'.Θ U).val a 0 0 - (h.Θ U).val a 0 0) =
      d (direction a.val.domain) (dc (direction a.val.domain) ((h.psiForm h' U).val a)) := by
  change (Complex.I / (2 * (Real.pi : ℂ))) •
    (h'.lineTheta a.val - h.lineTheta a.val) = _
  rw [smul_sub,h.formula_149,h'.formula_149,h.psiForm_val,map_sub,map_sub]

def dcPsi (U : Opens X) : L.BaseForm U where
  val a := dc (direction a.val.domain) ((h.psiForm h' U).val a)
  change a b ha hb e := by
    rw [(h.psiForm h' U).change a b ha hb e]
    exact ((a.substitution b e).pullForm_dc _).symm

theorem dcPsi_real (a : L.Inside U) :
    cbar a.val.domain ((h.dcPsi h' U).val a) = (h.dcPsi h' U).val a := by
  apply dc_real
  change cbar a.val.domain ((h.psiForm h' U).val a) = _
  rw [h.psiForm_val,map_sub,localWeight,localWeight,cbar_scalar,cbar_scalar,
    h.phi_real,h'.phi_real]

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
