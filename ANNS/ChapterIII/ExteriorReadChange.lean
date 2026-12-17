module

public import ANNS.ChapterIII.ExteriorChartRead
public import ANNS.ChapterIII.ChartDerivatives

/-! # ANNS III.2.17. Exterior coordinates in any admissible holomorphic chart. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

theorem jacobian_cocycle {a b c : Chart X}
    (ha : A.Admits a) (hb : A.Admits b) (hc : A.Admits c)
    (hx : x ∈ a.e.source) (hy : x ∈ b.e.source) (hz : x ∈ c.e.source) :
    Jacobian.hol (c.e ∘ a.e.symm) (a.e x) =
      Jacobian.hol (c.e ∘ b.e.symm) (b.e x) * Jacobian.hol (b.e ∘ a.e.symm) (a.e x) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,Jacobian.hol_mulVec,Jacobian.hol_mulVec,Jacobian.hol_mulVec]
  exact DFunLike.congr_fun (Chart.deriv_comp (G := id) (hb.transition hc hy hz)
    (ha.transition hb hx hy) hx hy) _

def readAt (p : ℕ) (a : Chart X) (x : X) :
    (forms h p).V x →ₗ[ℂ] Bidegree.Alg a.dim :=
  (Bidegree.back (Jacobian.hol (h.coord x ∘ a.e.symm) (a.e x))).toLinearMap.comp
    (exteriorRead h p x x)

theorem readAt_change {a b : Chart X} (ha : A.Admits a) (hb : A.Admits b)
    (hx : x ∈ a.e.source) (hy : x ∈ b.e.source) (v : (forms h p).V x) :
    readAt h p a x v =
      Bidegree.back (Jacobian.hol (b.e ∘ a.e.symm) (a.e x)) (readAt h p b x v) := by
  simp only [readAt,LinearMap.comp_apply,AlgHom.toLinearMap_apply,back_mul,
    ← jacobian_cocycle ha hb (h.admitted x) hx hy (h.mem x)]

theorem readAt_standard (z : X) (hz : x ∈ (h.coord z).source) (v : (forms h p).V x) :
    readAt h p ⟨n,h.coord z⟩ x v =
      fromCoordinates n p ((forms h p).data.read z x v) :=
  (exteriorRead_change h z x hz (h.mem x) v).symm

theorem readAt_degree (a : Chart X) (v : (forms h p).V x) :
    ofType p 0 (readAt h p a x v) :=
  back_type _ (coordinate_iff.mp ⟨(forms h p).data.read x x v,rfl⟩)

end Tangent


end ANNS.ChapterIII.ComplexGeometry
