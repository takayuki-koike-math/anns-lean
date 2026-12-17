module

public import ANNS.ChapterIII.QuotientEvaluation
public import ANNS.ChapterIII.ProjectiveTwist
public import ANNS.ChapterIII.DualTransition
public import ANNS.ChapterIII.NativeCoefficient

/-! # ANNS III.2.26. Holomorphic frames of the dual tautological bundle as quotient classes -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuotientLine

open scoped Matrix
set_option maxRecDepth 4096

open Tautological

abbrev dualLine (n : ℕ) := HolBundle.Line.dual (Tautological.bundle (basis n))

abbrev display (i : Fin (n+1)) : (dualLine n).data.Display :=
  (dualLine n).data.display (affine (pivot i)) (standard_chart i)
    ((dualLine n).data.localFrame (pivot i))

theorem display_mem (i : Fin (n+1)) (p : Space n) :
    p ∈ (display i).base ↔ p ∈ window (pivot i) :=
  ⟨fun h ↦ h.1,fun h ↦ ⟨h,h⟩⟩

theorem covers (p : Space n) : ∃ i, p ∈ (display i).base := by
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis n) p
  exact ⟨i,⟨hi,hi⟩⟩

theorem display_full (i : Fin (n+1)) (z : H n) : z ∈ (display i).domain :=
  ⟨mem_univ _,point_mem _ _,point_mem _ _⟩

theorem class_frame {p : Space n} {i : Fin (n+1)} (hp : p ∈ window (pivot i)) :
    fiberEquiv p ((kernelSpace p).mkQ (Pi.single i 1)) =
      ((dualLine n).data.localFrame (pivot i)).basis ⟨p,hp⟩ 0 := by
  apply LinearMap.ext
  intro w
  rw [fiberEquiv_mk,evaluation_apply,dotProduct_single_one]
  have h := Presentation.Dual.read_dual (Tautological.bundle (basis n)).data
    (i := pivot i) ⟨p,hp⟩ 0 w
  rw [(coordinates (basis n)).read_eq (i := pivot i) hp] at h
  exact h.symm

theorem section_change {p : Space n} {i j : Fin (n+1)}
    (hi : p ∈ (display i).base) (hj : p ∈ (display j).base) :
    (display i).coefficient (display j) 0 0 p =
      lead (pivot j) (generator (pivot i) p).val := by
  have h := Presentation.Dual.transpose (Tautological.bundle (basis n)).data
    (i := pivot i) (j := pivot j) hi.1 hj.1
  refine (Presentation.Metric.native_coeff (L := (dualLine n).data) (pivot i) (pivot j)
    hi.1 hj.1).trans ((congrArg (fun M : OneOne.Mat 1 ↦ M 0 0) h).trans ?_)
  exact Tautological.transition (basis n) hi.1 hj.1

end QuotientLine

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
