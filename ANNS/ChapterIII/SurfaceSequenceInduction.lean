module

public import ANNS.ChapterIII.SurfaceSequencePoints

/-! # ANNS III.2.71–72. Principalization by nested induction on residual colength and point count -/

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

/-- A finite list of actual point blowups principalizes the given ideal. -/
theorem Controlled.sequence (a : Controlled I n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), PointSequence I π m := by
  induction n generalizing R with
  | zero =>
    exact ⟨R,𝟙 R,0,.stop a.smooth (fun z => (a.bound z).principal)⟩
  | succ n ih =>
    generalize he : (excess I n).ncard = k
    induction k using Nat.strong_induction_on generalizing R with
    | ind k hk =>
      rcases (excess I n).eq_empty_or_nonempty with h|⟨z,hz⟩
      · exact ih (a.lower h)
      have hx := excess_bad I n hz
      have hp : a.smooth.chart.dimension z = 1+1 := a.smooth.chart.dimension_iff.mpr
        (a.surface z hx)
      have hl := a.decrease hz hp
      rw [he] at hl
      obtain ⟨T,π,m,b⟩ := hk _ hl (a.transform hp) rfl
      exact ⟨T,π ≫ blowdown a.smooth hp,1+m,.next a.smooth hp hx b⟩

theorem point_sequence (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact (bad I)) (hd : ∀ x ∈ bad I, ModeledAt R x 2)
    (hb : ∀ x ∈ bad I, ∃ n, Bound (I.atPoint x) n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), PointSequence I π m := by
  obtain ⟨_,a⟩ := uniform h hi hc hd hb
  exact a.sequence

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
