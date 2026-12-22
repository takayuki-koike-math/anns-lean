module

public import ANNS.ChapterIII.SurfaceLocusFiniteness

/-! # ANNS III.2.71–72. Uniform control on the compact nonprincipal locus -/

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

/-- The dimension condition is local to the points requiring modification. -/
structure Controlled (I : DefiningIdeal R) (n : ℕ) : Prop where
  smooth : IsComplexManifold R
  finiteGen : LocallyFinitelyGenerated I.asModule
  compact : IsCompact (bad I)
  surface : ∀ x ∈ bad I, ModeledAt R x 2
  bound : ∀ x, Bound (I.atPoint x) n

theorem Controlled.finite (a : Controlled I n) : (bad I).Finite := by
  have h := bad_finite (example_2_31_i a.smooth) a.finiteGen a.compact
    (fun z _ => ⟨n,a.bound z⟩)
  rwa [inter_self] at h

theorem uniform (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact (bad I)) (hd : ∀ x ∈ bad I, ModeledAt R x 2)
    (hb : ∀ x ∈ bad I, ∃ n, Bound (I.atPoint x) n) : ∃ n, Controlled I n := by
  have hf := bad_finite (example_2_31_i h) hi hc (fun z hz => hb z hz.1)
  rw [inter_self] at hf
  have hs (z : R.space) : ∃ n, Bound (I.atPoint z) n := by
    by_cases hz : (I.atPoint z).IsPrincipal
    · exact ⟨0,Bound.of_principal hz _⟩
    exact hb z hz
  choose r hr using hs
  obtain ⟨n,hn⟩ := (hf.image r).exists_le
  refine ⟨n,h,hi,hc,hd,?_⟩
  intro z
  by_cases hz : (I.atPoint z).IsPrincipal
  · exact Bound.of_principal hz n
  exact (hr z).mono (hn _ (mem_image_of_mem r hz))

/-- Points at which the smaller induction bound is not yet known to hold. -/
def excess (I : DefiningIdeal R) (n : ℕ) : Set R.space :=
  {z | ¬ Bound (I.atPoint z) n}

theorem excess_bad (I : DefiningIdeal R) (n : ℕ) : excess I n ⊆ bad I :=
  fun _ hz hp => hz (Bound.of_principal hp n)

theorem Controlled.lower (a : Controlled I (n+1)) (he : excess I n = ∅) :
    Controlled I n := by
  refine ⟨a.smooth,a.finiteGen,a.compact,a.surface,?_⟩
  intro z
  by_contra hz
  exact (show z ∉ excess I n by simp [he]) hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
