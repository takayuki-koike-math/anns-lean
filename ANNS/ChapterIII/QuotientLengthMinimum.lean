module

public import ANNS.ChapterIII.QuotientLengths

/-! # ANNS III.2.26. The metric is the quotient metric on every fiber and every vector -/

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

theorem local_read {p : Space n} {i : Fin (n+1)} (hi : p ∈ (display i).base)
    (a : Module.Dual ℂ (Fiber p)) :
    (display i).frame.read p a 0 = a (generator (pivot i) p) := by
  rw [show (display i).frame.read p a 0 = (dualLine n).data.read (pivot i) p a 0 from
    Presentation.Metric.native_read (L := (dualLine n).data) _ hi.1 a]
  let q : window (pivot i) := ⟨p,hi.1⟩
  have he := Presentation.Dual.pairing (bundle (basis n)).data (i := pivot i)
    (x := q.val) hi.1 a (((bundle (basis n)).data.localFrame (pivot i)).basis q 0)
  rw [Presentation.Dual.read_basis (bundle (basis n)).data (i := pivot i) q 0,
    frame_generator (basis n) (pivot i) q,dotProduct_single_one] at he
  exact he

theorem eval_iff {p : Space n} {i : Fin (n+1)} (hi : p ∈ (display i).base)
    (a : Module.Dual ℂ (Fiber p)) (v : H (n+1)) :
    evaluation p v = a ↔ (generator (pivot i) p).val ⬝ᵥ v = a (generator (pivot i) p) := by
  constructor
  · rintro rfl
    rfl
  intro h
  apply LinearMap.ext
  intro t
  rw [← expand (pivot i) (p := p) hi.1 t,map_smul,map_smul,eval_generator,h]

theorem metric_minimum (p : Space n) (a : Module.Dual ℂ (Fiber p)) :
    IsLeast (FubiniStudy.sq '' {v | evaluation p v = a}) ((metric n).form p a a).re := by
  obtain ⟨i,hi⟩ := covers p
  have he : {v | evaluation p v = a} =
      {v | (generator (pivot i) p).val ⬝ᵥ v = a (generator (pivot i) p)} :=
    Set.ext fun v ↦ eval_iff hi a v
  rw [he]
  change IsLeast _ (((data n).globalPair p a a).re)
  rw [(data n).global_eq i hi,(data n).pair_diag,Complex.ofReal_re]
  change IsLeast _ (‖(display i).frame.read p a 0‖^2 * localLength i p)
  rw [local_read hi,localLength,← div_eq_mul_inv]
  exact quotient_sq (fun h ↦ generator_ne (pivot i) hi.1 (Subtype.ext h)) _

theorem quotient_metric (p : Space n) (u : H (n+1) ⧸ kernelSpace p) :
    IsLeast (FubiniStudy.sq '' {v | (kernelSpace p).mkQ v = u})
      ((metric n).form p (fiberEquiv p u) (fiberEquiv p u)).re := by
  have h := metric_minimum p (fiberEquiv p u)
  simp_rw [← fiberEquiv_mk,(fiberEquiv p).injective.eq_iff] at h
  exact h

end QuotientLine

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
