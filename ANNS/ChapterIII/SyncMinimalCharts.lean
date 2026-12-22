module

public import ANNS.ChapterIII.SyncSharedIdeal

/-! # ANNS III.2.71–72. Coordinate parameters for minimal embeddings in two different manifolds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing Atlas ChartModel
open SurfaceDescent.Curve SurfaceDescent Dimension Components
open Branches Monomial.Parameters
variable {x : G.space} {Ω : Opens (H (n+1))} {U₀ : Opens R.space} {V₀ : Opens S.space}

theorem paired_parameters (p : MinimalAt i x) (q : MinimalAt j x)
    (a : ModeledAt R (i.val.base x) n) (g : IsComplexManifold S) :
    ∃ (s : Fin n → LocalRing R (i.val.base x)) (t : Fin n → LocalRing S (j.val.base x)),
      maximalIdeal (LocalRing R (i.val.base x)) = Ideal.span (range s) ∧
      maximalIdeal (LocalRing S (j.val.base x)) = Ideal.span (range t) ∧
      ∀ k, Pullback.sharp i x (s k) = Pullback.sharp j x (t k) := by
  let _ := ((corollary_2_5 g).2 (j.val.base x)).1
  obtain ⟨s,e⟩ := MinimalAmbient.generators a
  obtain ⟨t,k,c⟩ := lift_generators _ q.surj q.ker _ (p.project s e)
  exact ⟨s,t,e,k,fun l => (c l).symm⟩

theorem paired_coordinates (p : MinimalAt i x) (q : MinimalAt j x)
    (a : ModeledAt R (i.val.base x) (n+1)) (b : ModeledAt S (j.val.base x) (n+1))
    (h : IsComplexManifold R) (g : IsComplexManifold S) :
    ∃ (Ω : Opens (H (n+1))) (o : Ω) (f : model Ω ⟶ R) (u : model Ω ⟶ S)
      (_hf : LocallyRingedSpace.IsOpenImmersion f.val)
      (_hu : LocallyRingedSpace.IsOpenImmersion u.val)
      (l : f.val.base o = i.val.base x) (r : u.val.base o = j.val.base x),
      ∀ k, Pullback.sharp i x (chartGerm f _ ⟨o,trivial,l⟩ k) =
        Pullback.sharp j x (chartGerm u _ ⟨o,trivial,r⟩ k) := by
  obtain ⟨s,t,c,d,e⟩ := paired_parameters p q a g
  obtain ⟨D,hd,f⟩ := parametrize h a s c
  obtain ⟨E,he,u⟩ := parametrize g b t d
  let o : (D ⊓ E : Opens (H (n+1))) := ⟨0,hd,he⟩
  obtain ⟨F,hf,l,y⟩ := f _ o rfl inf_le_left
  obtain ⟨U,hu,r,v⟩ := u _ o rfl inf_le_right
  refine ⟨_,o,F,U,hf,hu,l,r,?_⟩
  intro k
  rw [chart_germ_eq l k _ (y k),chart_germ_eq r k _ (v k)]
  exact e k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
