module

public import ANNS.ChapterIII.SurfaceLocusControl

/-! # ANNS III.2.71–72. Decreasing the number of points exceeding a given colength -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates Cartier Cartier.Pullback LocalEquation
open QuotientCoherence (germAt)
open IsLocalRing PointBlowup PointPrincipal
open scoped ENat
open ANNS.ChapterIII.Coherence
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {n m k : ℕ} {I : DefiningIdeal R} {x : R.space} {W : Set R.space}
    {U V : Opens R.space} {Q : Ideal A} {J : Ideal B}
variable {π : T ⟶ R} {ρ : S ⟶ T} {y : T.space}

theorem Bound.at_center (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (a : Bound (I.atPoint x) (n+1))
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x) :
    Bound ((extendIdeal (blowdown h hp) I).atPoint z) n := by
  have := ((corollary_2_5 h).2 ((blowdown h hp).val.base z)).1
  have := ((corollary_2_5 (PointBlowup.manifold h hp).1).2 z).2.1
  rw [extended_stalk]
  exact Bound.step (by rwa [hz]) (blowdown_chart h hp z hz)

theorem Controlled.transform (a : Controlled I (n+1)) (hp : a.smooth.chart.dimension x = 1+1) :
    Controlled (extendIdeal (blowdown a.smooth hp) I) (n+1) := by
  have g := (PointBlowup.manifold a.smooth hp).1
  have b := blowdown_over a.smooth hp
  refine ⟨g,extend_finite _ a.finiteGen,bad_proper b a.finiteGen a.compact,?_,?_⟩
  · intro z hz
    rw [← g.chart.dimension_iff,dimension b a.smooth g,a.smooth.chart.dimension_iff]
    exact a.surface _ (bad_image (I := I) (blowdown a.smooth hp) (show z ∈ bad (extendIdeal (blowdown a.smooth hp) I) from hz))
  intro z
  by_cases hy : (blowdown a.smooth hp).val.base z = x
  · exact (Bound.at_center (I := I) a.smooth hp (a.bound x) z hy).mono (Nat.le_succ _)
  exact Bound.away (I := I) (y := z) b hy (a.bound _)

theorem Controlled.decrease (a : Controlled I (n+1)) (hx : x ∈ excess I n)
    (hp : a.smooth.chart.dimension x = 1+1) :
    (excess (extendIdeal (blowdown a.smooth hp) I) n).ncard < (excess I n).ncard := by
  have b := blowdown_over a.smooth hp
  have hf := a.finite.subset (excess_bad I n)
  have hlt : excess I n \ {x} ⊂ excess I n :=
    ⟨sdiff_subset,fun e => (e hx).2 (mem_singleton _)⟩
  have hmap (z) (hz : z ∈ excess (extendIdeal (blowdown a.smooth hp) I) n) :
      (blowdown a.smooth hp).val.base z ∈ excess I n \ {x} := by
    have hn : (blowdown a.smooth hp).val.base z ∉ ({x} : Set R.space) :=
      fun he => hz (Bound.at_center (I := I) a.smooth hp (a.bound x) z he)
    exact ⟨fun h => hz (Bound.away (I := I) (y := z) b hn h),hn⟩
  exact lt_of_le_of_lt (ncard_le_ncard_of_injOn _ hmap
    (fun z hz _ _ he => b.away.injective (hmap z hz).2 he) (hf.subset sdiff_subset))
    (ncard_lt_ncard hlt hf)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
