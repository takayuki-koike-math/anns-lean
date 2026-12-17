module

public import ANNS.ChapterIII.OperatorCoefficients
public import ANNS.ChapterIII.AtlasSheaf
public import ANNS.ChapterII.GeometricDescentLocal

/-! # ANNS III.2.11–13. Holomorphic matrices and pointwise inversion -/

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

abbrev Rect (s r : ℕ) := Matrix (Fin s) (Fin r) ℂ

def op (M : Rect s r) : H r →L[ℂ] H s := (Matrix.toLin' M).toContinuousLinearMap

theorem op_apply (M : Rect s r) (v : H r) : op M v = M *ᵥ v := rfl

theorem op_column (M : Rect s r) (j : Fin r) : op M (Pi.single j 1) = M.col j :=
  M.mulVec_single_one j

theorem matrix_iff {M : X → Rect s r} :
    A.Good (fun z ↦ op (M z)) x ↔ ∀ i j, A.Good (fun z ↦ M z i j) x := by
  rw [good_columns]
  simp only [op_column,good_pi]
  exact forall_comm

theorem local_functions (A : Atlas X) : GeometricDescent.Local A.functions :=
  fun h he ↦ Atlas.Good.congr h he.symm

theorem invert {U : Opens X} {g : X → ComplexGL r}
    (h : ∀ x ∈ U, A.Good (fun z ↦ op (g z).val) x) :
    ∀ x ∈ U, A.Good (fun z ↦ op (g z).inv) x := by
  have hr : RegularGL A.functions U g :=
    (GeometricDescent.Local.regular_iff (B := A.functions) (U := U) (local_functions A) g).mpr
      fun i j x hx ↦ (matrix_iff.mp (h x hx)) i j
  exact fun x hx ↦ matrix_iff.mpr fun i j ↦ hr.2 i j x hx

theorem gl_iff {U : Opens X} {g : X → ComplexGL r} :
    RegularGL A.functions U g ↔
      ∀ x ∈ U, A.Good (fun z ↦ op (g z).val) x :=
  ⟨fun h x hx ↦ matrix_iff.mpr fun i j ↦ h.1 i j x hx,
    fun h ↦ (GeometricDescent.Local.regular_iff (B := A.functions) (U := U) (local_functions A) g).mpr
      fun i j x hx ↦ (matrix_iff.mp (h x hx)) i j⟩

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
