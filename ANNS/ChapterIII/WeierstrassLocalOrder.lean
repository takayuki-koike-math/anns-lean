module

public import ANNS.ChapterIII.WeierstrassFirstCoordinate

/-! # ANNS v1.2 p.516. A simple local parameter detected by a tangent vector -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

open KodairaEmbedding IsLocalRing

abbrev curveDim : PureDim (surface L) 1 := (torusAtlas L).pure_iff.mpr (curvePure L)
abbrev smooth : IsComplexManifold (surface L) := (torusAtlas L).manifold
abbrev origin : Weil.Component (surface L) := CurveIndex.point (smooth L) (curveDim L) (0 : Torus L)
abbrev originEq (x : Torus L) : LocalRing (surface L) x :=
  (Principal.equation (smooth L) (origin L)).germ x

theorem maximal_eq_origin :
    maximalIdeal (LocalRing (surface L) (0 : Torus L)) = Ideal.span {originEq L 0} := by
  unfold originEq
  rw [← equation_span]
  exact (Dimension.point_ideal (R := surface L) (0 : Torus L)).symm

variable {D : Opens (Torus L)} (hD : (0 : Torus L) ∈ D) (t : (torusAtlas L).Ring D)
    (ht : ∀ p : D, t.val p = parameter L 0 p.val)

include hD ht in
theorem parameter_not_square :
    germAt (surface L) hD t ∉ maximalIdeal (LocalRing (surface L) (0 : Torus L)) ^ 2 := by
  let A := torusAtlas L
  let v : H (A.chart 0).dim := fun _ ↦ 1
  let c := tangentCurve A 0 v
  have hj : (tangentJet c (germAt (surface L) hD t)).snd = 1 := by
    rw [tangent_germ c hD t]
    have he : Atlas.extend t ∘ c.fn =ᶠ[𝓝 (0:ℂ)]
        (fun p ↦ (A.chart 0).e p (0:Fin 1) - (A.chart 0).e 0 (0:Fin 1)) ∘ c.fn := by
      filter_upwards [c.near hD] with z hz
      have h := (Atlas.extend_eq t ⟨c.fn z,hz⟩).trans (ht _)
      change Atlas.extend t (c.fn z) = _
      rw [h,parameter,add_zero]
      rfl
    exact he.deriv_eq.trans (curve_coordinate v (0:Fin 1))
  intro hs
  have hk := RingHom.mem_ker.mp (first_square c hs)
  rw [hk] at hj
  exact zero_ne_one hj

include hD ht in
theorem parameter_assoc :
    Associated (germAt (surface L) hD t) (originEq L 0) := by
  have hm : germAt (surface L) hD t ∈ maximalIdeal (LocalRing (surface L) (0 : Torus L)) := by
    apply ((surface L).value_eq_zero ⟨(0 : Torus L),hD⟩ t).mp
    exact (Atlas.value t ⟨(0 : Torus L),hD⟩).trans ((ht _).trans (parameter_self L 0))
  rw [maximal_eq_origin] at hm
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hm
  have hu : IsUnit a := by
    by_contra h
    apply parameter_not_square L hD t ht
    rw [ha,sq]
    exact Ideal.mul_mem_mul (by rw [maximal_eq_origin]; exact Ideal.subset_span (mem_singleton _)) h
  rw [ha]
  exact associated_mul_unit_left _ _ hu

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
