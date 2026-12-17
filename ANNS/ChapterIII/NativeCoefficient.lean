module

public import ANNS.ChapterIII.LineNormDescent
public import ANNS.ChapterIII.DualLocalFrame

/-! # ANNS III.2.23. Comparison with transition matrices in native line frames -/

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

theorem native_column (i : L.I) (hx : x ∈ L.U i) :
    (L.localFrame i).write x (Pi.single 0 1) = L.write i x (Pi.single 0 1) := by
  rw [(L.localFrame i).column hx,← Dual.read_basis L (i := i) ⟨x,hx⟩ 0]
  exact (L.write_read hx _).symm

theorem native_read (i : L.I) (hx : x ∈ L.U i) (v : V x) :
    (L.localFrame i).read x v 0 = L.read i x v 0 := by
  let b := L.display (A.chart x) (A.admits_chart x) (L.localFrame i)
  have hb : x ∈ b.base := ⟨A.mem x,hx⟩
  have e := congrArg (fun w ↦ L.read i x w 0) (frame_span b hb v)
  change L.read i x v 0 = L.read i x ((L.localFrame i).read x v 0 •
    (L.localFrame i).write x (Pi.single 0 1)) 0 at e
  rw [native_column i hx,map_smul,L.read_write hx,Pi.smul_apply,Pi.single_eq_same,
    smul_eq_mul,mul_one] at e
  exact e.symm

theorem native_coeff (i j : L.I) (hi : x ∈ L.U i) (hj : x ∈ L.U j) :
    (L.localFrame i).read x ((L.localFrame j).write x (Pi.single 0 1)) 0 =
      (L.transition i j x).val 0 0 := by
  rw [native_column j hj,native_read i hi]
  have e := congrFun (L.transition_apply hi hj (Pi.single 0 1)) 0
  simpa [Matrix.mulVec,dotProduct] using e.symm

theorem self_coeff (ha : x ∈ a.base) : a.coefficient a 0 0 x = 1 := by
  rw [Display.coefficient,a.frame.read_write (a.valid ha),Pi.single_eq_same]

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
