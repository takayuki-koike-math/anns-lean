module

public import ANNS.ChapterIII.ResolutionPrefixData

/-! # ANNS III.2.71–72. Every admissible step may precede a locally finite tower -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
open OpenRestriction.Levels Separated
variable {φ : T ⟶ R} {ψ : S ⟶ T}
variable (t : Tower ψ (φ.val.base ⁻¹' W))

variable (d : Admissible φ W)

include d in
theorem first : Over (initial t 0) ∅ := by
  rcases d with h|⟨_,h,_⟩
  · exact identity_over h.target h.targetReduced
  exact identity_over h.over.target h.over.targetReduced

theorem stage (d : Admissible φ W) : ∀ n, Admissible (edge t n) ((initial t n).val.base ⁻¹' W)
  | 0 => d
  | 1 => Or.inl t.start
  | n+2 => t.stage n

include d in
theorem finite (K : Set R.space) (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∃ B ⊆ (initial t n).val.base ⁻¹' (W \ K),
      Over (tail t n) B ∧ Over (edge t n) B := by
  have hp : IsProperMap φ.val.base := by
    rcases d with h|⟨_,h,_⟩
    · exact h.proper
    exact h.over.proper
  obtain ⟨m,hm⟩ := eventually_atTop.1 (t.finite _ (hp.isCompact_preimage hk))
  apply eventually_atTop.2
  refine ⟨m+2,?_⟩
  intro n hn
  obtain ⟨l,rfl⟩ : ∃ l, n = l+2 := ⟨n-2,by omega⟩
  obtain ⟨B,hb,ht,he⟩ := hm l (by omega)
  exact ⟨B,hb,ht,he⟩

def prepend (d : Admissible φ W) : Tower (ψ ≫ φ) W where
  level := obj t
  initial := initial t
  edge := edge t
  tail := tail t
  start := first t d
  next := next t
  stage := stage t d
  compatible := compatible t
  factor := factor t
  finite := finite t d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix
