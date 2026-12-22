module

public import ANNS.ChapterIII.NaturalCoverage

/-! # ANNS III.2.71–72. A finite thin_prefix must hit a determining subset of the singular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

theorem thin_prefix (h : IsComplexSpace R) (hr : Reduced R) (hs : (singular R).Nonempty)
    (b : Tower π (singular R)) (a : ¬ Reached R) (n : ℕ) :
    ∃ A, Thin R A ∧ ∃ k ≤ n, Steps (b.initial n) A k := by
  induction n with
  | zero => exact ⟨∅,.start hs,0,le_rfl,.iso b.start⟩
  | succ n ih =>
    obtain ⟨A,t,k,l,s⟩ := ih
    rw [b.next n]
    rcases b.stage n with e | ⟨W,e,w⟩
    · exact ⟨A,t,k+0,by omega,s.comp (.iso e)⟩
    have v := s.over t.analytic (t.dense h hr)
    refine ⟨A ∪ (b.initial n).val.base '' W,⟨union_image v e.over.analytic,
      union_subset t.inside (image_subset_iff.mpr w),?_⟩,k+1,Nat.succ_le_succ l,
      (s.enlarge subset_union_left).comp (.single e ?_)⟩
    · exact fun u => a ⟨A,t,_,_,k,s,W,e.smooth,w,u⟩
    exact image_subset_iff.mp subset_union_right

theorem Detects.reached (t : Detects R K) (h : IsComplexManifold T)
    (b : Tower π (singular R)) : Reached R := by
  by_contra a
  have u := b.start.target
  have v := b.start.targetReduced
  obtain ⟨n,W,w,e,_⟩ := (b.finite K t.compact).exists
  obtain ⟨A,d,_,_,s⟩ := thin_prefix u v t.meets b a n
  exact t.determines d (touched h (s.over d.analytic (d.dense u v)) e w)

theorem necessary (d : DesingularizationInput) (h : IsComplexSpace R) (hr : Reduced R)
    (t : Detects R K) : Reached R := by
  obtain ⟨T,π,v,⟨b⟩⟩ := d R h hr
  exact t.reached v b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
