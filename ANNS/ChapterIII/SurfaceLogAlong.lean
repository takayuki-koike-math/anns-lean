module

public import ANNS.ChapterIII.SurfaceBoundaryTotal

/-! # ANNS III.2.71–72. Principalization followed by embedded resolution of the support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open Curve
attribute [local instance] Square.immersion
variable {K : Set R.space} {U V : Opens R.space}

/-- The ideal has been made invertible on the whole space upstairs.
The crossing condition is currently needed over K only. -/
structure LogAlong (I : DefiningIdeal R) (K : Set R.space) (π : T ⟶ R) (n : ℕ) : Prop where
  smooth : IsComplexManifold T
  steps : Steps π I.support n
  proper : Over π I.support
  invertible : Modules.Invertible (extendIdeal π I).asModule
  good : ∀ z ∈ π.val.base ⁻¹' (K ∩ I.support),
    ModeledAt T z 2 ∧ SimpleAt T (π.val.base ⁻¹' I.support) z

theorem log_along (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hn : Dense I.supportᶜ) (hc : IsCompact K)
    (hd : ∀ z ∈ K ∩ I.support, ModeledAt R z 2)
    (p : Principalization I π n) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (m : ℕ), LogAlong I K (ρ ≫ π) (n+m) := by
  have g := p.seq.smooth
  have hw := support_of_invertible g p.invertible
  rw [extend_support] at hw
  have hk := p.modification.proper.isCompact_preimage hc
  have ht : ∀ z ∈ π.val.base ⁻¹' K ∩ π.val.base ⁻¹' I.support, ModeledAt T z 2 :=
    fun z hz => modeled_over (y := z) p.modification h g (hd _ ⟨hz.1,hz.2⟩)
  obtain ⟨S,ρ,m,t,_,e,he⟩ := resolve_total hw hk ht
  have st := (p.seq.steps (bad_support I)).comp t
  have b := st.over (analytic_support I hi) hn
  refine ⟨S,ρ,m,e.1,st,b,?_,?_⟩
  · apply invertible_of_principal_stalks e.1 (extend_finite _ hi)
    · rw [extend_support]; exact b.dense
    rw [extend_comp]
    exact fun z => principal_extended ρ z (p.seq.principal _)
  intro z hz
  exact ⟨modeled_over (y := z) b h e.1 (hd _ hz),he z ⟨hz.1,hz.2⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
