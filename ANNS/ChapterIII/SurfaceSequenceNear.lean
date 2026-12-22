module

public import ANNS.ChapterIII.SurfaceSequenceGlobal

/-! # ANNS III.2.71–72. Resolving every nonprincipal surface point over a compact set -/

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
attribute [local instance] OpenLift.incl_open
open IdentityGluing
variable {K : Set R.space}

theorem bad_restrict (I : DefiningIdeal R) (U : Opens R.space) :
    bad (Resolution.restrict I U) = (inclusion R U).val.base ⁻¹' bad I := by
  ext z
  exact not_congr (principal_open (I := I) (inclusion R U) z)

theorem bad_isolated (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : ∀ x ∈ K ∩ bad I, ModeledAt R x 2) : IsolatedAlong (bad I) K := by
  intro z hz
  obtain ⟨k,a⟩ := surface_bound h (hd z hz) (I.atPoint z)
  exact isolate_of_eventually hz.2 (Bound.near (example_2_31_i h) (I.finite_iff.mp hi z) a)

/-- Only the nonprincipal points in K have to lie on surface components.
Neither the support nor the nonprincipal locus is assumed to be discrete. -/
theorem principalize_near (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (hd : ∀ x ∈ K ∩ bad I, ModeledAt R x 2) :
    (K ∩ bad I).Finite ∧
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ bad I = K ∩ bad I ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (m : ℕ),
        Principalization (Resolution.restrict I U) π m := by
  have ha := bad_isolated h hi.1 hd
  have hf := finite_along (bad_closed hi.1) hc ha
  obtain ⟨U,hu,e⟩ := exact_neighborhood (bad_closed hi.1) ha
  have hm : bad (Resolution.restrict I U) ⊆ (inclusion R U).val.base ⁻¹' (K ∩ bad I) := by
    rw [bad_restrict]
    exact fun z hz => e.le ⟨z.property,hz⟩
  have hc' := ((hf.preimage (embedding (inclusion R U)).injective.injOn).subset hm).isCompact
  have hs := example_2_3_open h U
  have hco := restrict_coherent h hi U
  exact ⟨hf,U,hu,e,principalize hs hco.1 ((restrict_nonzero h hi hn U).dense hs hco.1) hc'
    (fun z hz => ModeledAt.of_open (inclusion R U) (hd _ (hm hz)))⟩

theorem surface_168 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (hd : ∀ x ∈ K ∩ bad I, ModeledAt R x 2) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (m : ℕ), IsComplexManifold T ∧
        Steps π (Resolution.restrict I U).support m ∧ Over π (bad (Resolution.restrict I U)) ∧
        ∃! D : Cartier.Divisor T, ∃ hD : Effective D,
          extendIdeal π (Resolution.restrict I U) = Twist.ideal hD := by
  obtain ⟨_,U,hu,_,T,π,m,a⟩ := principalize_near h hi hn hc hd
  exact ⟨U,hu,T,π,m,a.seq.smooth,a.seq.steps (bad_support _),a.modification,a.cartier⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
