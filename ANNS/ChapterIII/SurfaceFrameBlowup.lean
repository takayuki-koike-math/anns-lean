module

public import ANNS.ChapterIII.SurfaceFrameTransform

/-! # ANNS III.2.71–72. A point blowup decreases the Tjurina number of a singular curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates

namespace Transform

variable {a : LocalRing R (π.val.base y)} {s w : LocalRing T y}

theorem nonzero (t : Transform π y a s w m) : w ≠ 0 :=
  fun hw => t.proper (by rw [hw]; exact dvd_zero _)

theorem smooth (t : Transform π y a s w m)
    (ha : a ∉ maximalIdeal (LocalRing R (π.val.base y)) ^ 2) :
    sharp π y a = s * w ∧ maximalIdeal (LocalRing T y) ≤ Ideal.span {s,w} := by
  have hz : m = 0 := by
    by_contra hn
    exact ha (Ideal.pow_le_pow_right (by omega : 2 ≤ m+1) t.order.mem)
  exact ⟨by simpa only [hz,zero_add,pow_one] using t.factor,t.transverse hz⟩

theorem next (t : Transform π y a s w m)
    (ha : a ∈ maximalIdeal (LocalRing R (π.val.base y)) ^ 2)
    (hb : Order.coheight (tj R (π.val.base y) a) ≤ (n : ℕ∞) + 1) :
    Order.coheight (tj T y w) ≤ (n : ℕ∞) :=
  (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp ((t.shorter ha).trans hb)

end Transform

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x)

include hz in
theorem surface_above : ModeledAt (blowup h hp) z 2 := by
  have g := (PointBlowup.manifold h hp).1
  rw [← g.chart.dimension_iff,dimension (blowdown_over h hp) h g,hz]
  exact hp

include hz in
theorem fiber_equation :
    (vanishing (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x})).atPoint z =
      Ideal.map (sharp (blowdown h hp) z)
        (maximalIdeal (LocalRing R ((blowdown h hp).val.base z))) := by
  have hv : (vanishing R {x}).atPoint ((blowdown h hp).val.base z) =
      maximalIdeal (LocalRing R ((blowdown h hp).val.base z)) := by rw [hz,point_stalk]
  rw [← hv,← extended_stalk]
  exact ((blowdown_of_reduction h hp
    (I := vanishing R {x}) (m := 1) (reduces_of_eq (by rw [point_stalk,pow_one])) z hz).trans
      (pow_one _)).symm

include hz in
theorem blowdown_transform {a : LocalRing R ((blowdown h hp).val.base z)}
    (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical)
    (ha : a ∈ maximalIdeal (LocalRing R ((blowdown h hp).val.base z))) :
    ∃ s w m, Transform (blowdown h hp) z a s w m ∧
      (vanishing (blowup h hp) ((blowdown h hp).val.base ⁻¹' {x})).atPoint z = Ideal.span {s} := by
  obtain ⟨s,w,m,t⟩ := transform h (PointBlowup.manifold h hp).1
    (by rw [hz]; exact h.chart.dimension_iff.mp hp) (surface_above h hp z hz)
    (blowdown_chart h hp z hz) hn hr ha
  exact ⟨s,w,m,t,(fiber_equation h hp z hz).trans t.fiber⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
