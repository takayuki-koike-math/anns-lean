module

public import ANNS.ChapterIII.FiniteChangeNormal

/-! # ANNS III.2.71–72. Finite lifts over intermediate modifications are isomorphisms over their regular loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

open Oka.Grauert (onOpen)
open Normalization (modelFunctions modelAtlas)

theorem tail_over (a : Over f A) (hf : FiniteMap f)
    (b : Over π A) (e : u ≫ π = f) (ha : SmoothOff R A) :
    Over u (singular T) := by
  obtain ⟨hu,hs⟩ := finite_lift b hf a.onto e
  refine ⟨a.source,b.source,a.sourceReduced,b.sourceReduced,hu.1,hs,
    (theorem_2_52 b.source).2.1,?_,?_⟩
  · subst f
    exact a.dense.mono fun p hp ht => ht (smooth_preimage b ha (u.val.base p) hp)
  obtain ⟨i,hi⟩ := over_open _ _ _ _ u (lifted a b e hs) (smoothOpen T)
    (fun _ h => CurveNormalization.smooth_normal h) (fun x _ => hu.2 x)
  let V := (Opens.map u.val.base).obj (smoothOpen T)
  refine ⟨_,inclusion N V,OpenLift.incl_open _ _,?_,?_⟩
  · rw [OpenLift.incl_range,singular_eq,compl_compl]
    rfl
  rw [← hi]
  let _ := iso_open i
  exact comp_open _ _

theorem tail (a : Over f (singular R)) (hf : FiniteMap f) (P : Lifted f (singular R)) :
    Over P.lift (singular P.object) :=
  tail_over a hf (P.over a) P.eq (smooth_off_singular R)

theorem tail_empty (a : Over f (singular R)) (hf : FiniteMap f) (P : Lifted f (singular R))
    (h : IsComplexManifold P.object) : Over P.lift ∅ := by
  have t := tail a hf P
  have he : singular P.object = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp (h.chart p)
  rw [he] at t
  exact t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange
