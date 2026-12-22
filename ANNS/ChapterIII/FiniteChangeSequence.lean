module

public import ANNS.ChapterIII.FiniteChangeTail

/-! # ANNS III.2.71–72. The fixed normalization itself is a finite sequence for a curve with finite singular locus -/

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

theorem finite_steps (a : Over f (singular R)) (hf : FiniteMap f) (h : IsComplexManifold N)
    (hd : ∀ p, localDim R p ≤ 1) (hs : (singular R).Finite) :
    ∃ n, Steps f (singular R) n := by
  obtain ⟨P,hP⟩ := maximize a hf hs
  have he : ∀ p, localDim N p ≤ 1 := fun p =>
    (FiniteDimension.pointwise f a.source a.target hf p).trans (hd _)
  have k := P.manifold a hf h he hP (smooth_off_singular _)
  have s := P.steps.comp (Steps.iso (tail_empty a hf P k))
  rw [P.eq] at s
  exact ⟨_,s⟩

theorem normalization_steps (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) (hc : IsCompact (singular R)) :
    (∃ n, Steps (Normalization.ν h hr) (singular R) n) ∧
      ∃ t : Tower (Normalization.ν h hr) (singular R), Prefix.Stationary t := by
  have s := finite_steps (CurveNormalization.modification h hr) (Normalization.finite_map h hr)
    (CurveNormalization.normalization_smooth h hr hd) hd (hc.finite (Curve.centers h hr hd).1)
  exact ⟨s,Prefix.finite_iff_stationary.mp s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange
