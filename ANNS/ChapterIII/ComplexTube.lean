module

public import ANNS.ChapterIII.NormalRetraction
public import ANNS.ChapterIII.SmoothComplexSlice
public import ANNS.ChapterIII.BlowupAdaptedFrame

/-! # Strong retract neighborhoods of closed complex submanifolds -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

variable {Y : Type} [TopologicalSpace Y] {S : Set X} {n : ℕ}

def image_radial {V : Type} [TopologicalSpace V] (r : Radial S V) (e : X ≃ₜ Y) :
    Radial (e '' S) V where
  chart := r.chart.transHomeomorph e
  scale := r.scale
  continuous := r.continuous
  one := r.one
  mul := r.mul
  zero v := ⟨_,r.zero v,rfl⟩
  fixes := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,rfl,hv'⟩ := r.fixes x hx
    exact ⟨v,hv,rfl,hv'⟩

theorem complex_tube_image [T2Space X] [SecondCountableTopology X] {M : Atlas X}
    (k : IsSubmanifold M S) (a : M.Pure n) (b : k.atlas.Pure m) (e : X ≃ₜ Y) :
    Neighborhoods (e '' S) := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,image_empty]
    exact neighborhoods_of_open isOpen_empty
  let := a.charted
  let := b.charted
  let := a.real ∞
  let := b.real ∞
  let := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨G,N,_⟩ := ANNS.NormalTube.tubular_neighborhood (k.smooth_embedding b a)
  exact (image_radial (normal_model N ⟨x,hx⟩) e).cofinal

theorem complex_tube [T2Space X] [SecondCountableTopology X] {M : Atlas X}
    (k : IsSubmanifold M S) (a : M.Pure n) (b : k.atlas.Pure m) :
    Neighborhoods S := by
  simpa only [Homeomorph.refl_apply,image_id,Homeomorph.coe_refl] using
    complex_tube_image k a b (Homeomorph.refl X)

theorem smooth_ideal_tube (h : IsComplexManifold R) (hd : PureDim R n)
    (J : DefiningIdeal R) (u : IsComplexManifold J.object) (hu : PureDim J.object m)
    (e : R.space ≃ₜ Y) : Neighborhoods (e '' J.support) := by
  let := h.hausdorff
  let := h.countable
  have he := Resolution.StrictBlowup.Adapted.immersion (I := J) h u.chart
  have k : IsSubmanifold h.chart.atlas (range J.inclusionMap.val.base) :=
    definition_2_7.mpr ⟨J.inclusion_closed.isClosed_range,he.equations⟩
  have b : k.atlas.Pure m := by
    apply k.pure_iff.mpr
    rintro ⟨_,y,rfl⟩
    obtain ⟨r,hr,hi⟩ := he.equations_at y
    obtain ⟨q,hq,hf⟩ := hi.frame
    rw [((pure_iff u.chart).mp hu) y] at hr
    have heq : q = m := by
      exact Nat.add_right_cancel (hq.symm.trans (hr.trans (Nat.add_comm _ _)))
    subst q
    exact ⟨r,hf⟩
  rw [← show range J.inclusionMap.val.base = J.support from J.inclusion_range]
  exact complex_tube_image k ((pure_iff h.chart).mp hd) b e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
