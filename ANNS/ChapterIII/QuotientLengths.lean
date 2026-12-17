module

public import ANNS.ChapterIII.QuotientChart
public import ANNS.ChapterIII.EuclideanPair
public import ANNS.ChapterIII.LineNormDescent
public import ANNS.ChapterIII.CurveCoefficient

/-! # ANNS III.2.26. Descent of the quotient metric from each covector chart -/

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

def localLength (i : Fin (n+1)) (p : Space n) : ℝ :=
  (FubiniStudy.sq (generator (pivot i) p).val)⁻¹

theorem local_length (i : Fin (n+1)) (z : H n) :
    localLength i (point (pivot i) z) = (radial 1 z)⁻¹ := by
  rw [localLength,generator_eq,vector_sq]

theorem local_pos {i : Fin (n+1)} {p : Space n} (hi : p ∈ (display i).base) :
    0 < localLength i p :=
  inv_pos.mpr (sq_pos fun he ↦ generator_ne (pivot i) hi.1 (Subtype.ext he))

theorem local_change {i j : Fin (n+1)} {p : Space n}
    (hi : p ∈ (display i).base) (hj : p ∈ (display j).base) :
    localLength j p = ‖(display i).coefficient (display j) 0 0 p‖^2 * localLength i p := by
  have h := generator_change (e := pivot i) (d := pivot j) (p := p) hj.1
  have hn : lead (pivot j) (generator (pivot i) p).val ≠ 0 := by
    intro he
    rw [he,zero_smul] at h
    exact generator_ne (pivot i) hi.1 h
  have hs := congrArg (fun a : Fiber p ↦ FubiniStudy.sq a.val) h
  change FubiniStudy.sq (generator (pivot i) p).val =
    FubiniStudy.sq (lead (pivot j) (generator (pivot i) p).val • (generator (pivot j) p).val) at hs
  rw [sq_smul] at hs
  rw [section_change hi hj,localLength,localLength,hs,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),one_mul]

def data (n : ℕ) : Presentation.Metric.NormData (dualLine n).data (Fin (n+1)) where
  chart := display
  value := localLength
  cover := covers
  pos _ _ := local_pos
  smooth i := by
    change ContDiffOn ℝ ∞ (localLength i ∘ point (pivot i)) _
    rw [show localLength i ∘ point (pivot i) = fun z ↦ (radial 1 z)⁻¹ from funext (local_length i)]
    exact (radial_smooth 1).contDiffOn.inv (fun z _ ↦ (radial_pos z).ne')
  change _ _ _ := local_change

def metric (n : ℕ) : (dualLine n).data.Metric := (data n).metric

theorem length (i : Fin (n+1)) (z : H n) :
    (metric n).lengthSq (display i) (point (pivot i) z) = 1 / (1 + FubiniStudy.sq z) := by
  refine ((data n).length (x := point (pivot i) z) i
    ⟨point_mem _ _,point_mem _ _⟩).trans ((local_length i z).trans ?_)
  simp [radial]

end QuotientLine

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
