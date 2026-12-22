module

public import ANNS.ChapterIII.PrincipalPointMap

/-! # ANNS III.2.71–72. One point on an arbitrary complex manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
variable (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1)

theorem simple_blowdown :
    Crossings.Simple (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x}) := by
  let := h.hausdorff
  let := h.countable
  exact simple_fiber (origin h hp)

theorem blowdown_of_reduction (a : ReducesPower (I.atPoint x) m)
    (y : (blowup h hp).space) (hy : (blowdown h hp).val.base y = x) :
    (extendIdeal (blowdown h hp) I).atPoint y =
      (vanishing (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x})).atPoint y ^ m := by
  let := h.hausdorff
  let := h.countable
  let i := h.chart.identification.hom
  have : LocallyRingedSpace.IsOpenImmersion i.val := iso_open h.chart.identification
  have ha : ReducesPower ((extendIdeal i I).atPoint x) m :=
    ReducesPower.open_pull (T := h.chart.atlas.object) (x := x) (i := i) (I := I) a
  unfold blowdown
  rw [extend_comp]
  exact exceptional_of_reduction (origin h hp) ha y hy

theorem principal_blowdown (a : ReducesPower (I.atPoint x) m)
    (y : (blowup h hp).space) (hy : (blowdown h hp).val.base y = x) :
    ((extendIdeal (blowdown h hp) I).atPoint y).IsPrincipal := by
  rw [blowdown_of_reduction h hp a y hy]
  have hi := invertible_hypersurface (simple_blowdown h hp).1.1
  obtain ⟨z,_,e⟩ := (invertible_iff_local.mp hi).germs y
  rw [e,Ideal.span_singleton_pow]
  exact ⟨⟨_,rfl⟩⟩

theorem resolve_one (a : ReducesPower (I.atPoint x) m) (hs : I.support = {x})
    (hc : I.IsCoherent) : LogResolution I (blowdown h hp) := by
  have g := (PointBlowup.manifold h hp).1
  refine ⟨g,⟨1,Steps.point h hp (hs.ge (mem_singleton x))⟩,?_,?_,?_⟩
  · rw [hs]
    exact blowdown_over h hp
  · apply invertible_of_principal_stalks g (extend_finite _ hc.1)
    · rw [extend_support,hs]
      exact (blowdown_over h hp).dense
    intro y
    by_cases hy : (blowdown h hp).val.base y = x
    · exact principal_blowdown h hp a y hy
    rw [DefiningIdeal.off_support _ (by rw [extend_support,hs]; exact hy)]
    infer_instance
  rw [hs]
  exact simple_blowdown h hp

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
