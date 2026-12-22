module

public import ANNS.ChapterIII.PrincipalPointDirection

/-! # ANNS III.2.71–72. The exact total transform at every exceptional stalk -/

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
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {n m k : ℕ} {I : DefiningIdeal R} {J : DefiningIdeal M.object}
variable (c : Center M p n)
variable [T2Space X] [SecondCountableTopology X]

theorem simple_fiber : Crossings.Simple c.atlas.object c.divisor := by
  have hs := (exceptional_snc c).2
  rw [single_support] at hs
  exact hs

theorem fiber_generator (y : c.space) :
    ((vanishing c.atlas.object c.divisor).atPoint y).IsPrincipal := by
  have hi := invertible_hypersurface (simple_fiber c).1.1
  obtain ⟨z,_,e⟩ := (invertible_iff_local.mp hi).germs y
  exact ⟨⟨z,e⟩⟩

theorem exceptional_stalk (a : FullInitial c J m) (y : c.space) (hy : y ∈ c.divisor) :
    (extendIdeal c.morphism J).atPoint y =
      (vanishing c.atlas.object c.divisor).atPoint y ^ m := by
  apply principal_sandwich (fiber_generator c y) (at_zero hy)
  · exact (power_test c J m).mpr a.1 y hy
  · obtain ⟨w,hv,rfl⟩ := ray_through c y hy
    exact arc_detects c a w hv

theorem total_stalk (a : FullInitial c J m) (hs : J.support = {p}) (y : c.space) :
    (extendIdeal c.morphism J).atPoint y =
      (vanishing c.atlas.object c.divisor).atPoint y ^ m := by
  by_cases hy : y ∈ c.divisor
  · exact exceptional_stalk c a y hy
  have ha : AnalyticSubset c.atlas.object c.divisor :=
    analytic_preimage (point_over c).analytic c.morphism
  rw [DefiningIdeal.off_support _ (by rw [extend_support,hs]; exact hy),
    (vanishing c.atlas.object c.divisor).off_support (by rw [support_vanishing ha]; exact hy),
    ← Ideal.one_eq_top,one_pow]

theorem invertible (a : FullInitial c J m) (hs : J.support = {p}) (hc : J.IsCoherent) :
    Modules.Invertible (extendIdeal c.morphism J).asModule := by
  apply invertible_of_principal_stalks c.manifold (extend_finite c.morphism hc.1)
  · rw [extend_support,hs]
    exact (point_over c).dense
  intro y
  rw [total_stalk c a hs]
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp (fiber_generator c y)
  change (vanishing c.atlas.object c.divisor).atPoint y = Ideal.span {z} at hz
  rw [hz,Ideal.span_singleton_pow]
  exact ⟨⟨_,rfl⟩⟩

theorem resolve (a : FullInitial c J m) (hs : J.support = {p}) (hc : J.IsCoherent) :
    LogResolution J c.morphism := by
  have t : Steps c.morphism J.support 1 := Steps.chart c (by rw [hs]; exact mem_singleton _)
  have u := point_over c
  refine ⟨c.manifold,⟨1,t⟩,by rwa [hs],invertible c a hs hc,?_⟩
  rw [hs]
  exact simple_fiber c

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
