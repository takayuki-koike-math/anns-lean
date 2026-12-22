module

public import ANNS.ChapterIII.SyncPassageSplit

/-! # ANNS III.2.71–72. Comparison above an open after removing invisible stages -/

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
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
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
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}

/-- The two projections have the same full restriction over i. -/
def Coincide (i : G ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (π : T ⟶ R) (σ : L ⟶ R) : Prop :=
  Nonempty ((SharedOpen.diagonal i).Above π σ)

namespace Coincide

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem of_pair (e : Square i q₀ π) (d : Square i q₀ σ) : Coincide i π σ :=
  ⟨⟨_,q₀,e,d⟩⟩

theorem exchange (c : Coincide i π σ) (e : Square i q₀ π) : Nonempty (Square i q₀ σ) :=
  SharedOpen.exchange e (Classical.choice c)

theorem refl (i : G ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (π : T ⟶ R) :
    Coincide i π π := by
  obtain ⟨_,_,⟨d⟩⟩ := inverse_image i π
  exact of_pair d d

theorem symm (c : Coincide i π σ) : Coincide i σ π :=
  ⟨(Classical.choice c).flip⟩

theorem trans (c : Coincide i π σ) (d : Coincide i σ ψ₀) : Coincide i π ψ₀ := by
  obtain ⟨_,_,⟨e⟩⟩ := inverse_image i σ
  obtain ⟨s⟩ := c.symm.exchange e
  obtain ⟨t⟩ := d.exchange e
  exact of_pair s t

theorem restrict [LocallyRingedSpace.IsOpenImmersion i₂.val] (c : Coincide i π σ)
    (h : range i₂.val.base ⊆ range i.val.base) : Coincide i₂ π σ := by
  obtain ⟨f,hf,rfl⟩ := sub_open i₂ i h
  obtain ⟨e⟩ := c
  obtain ⟨_,_,⟨d⟩⟩ := inverse_image f e.down
  let _ := comp_open f i
  exact of_pair (nested e.first d) (nested e.second d)

end Coincide

namespace Passage

theorem unchanged (a : Passage K Z u v as₀)
    [LocallyRingedSpace.IsOpenImmersion i.val] (h : range i.val.base ⊆ K)
    (e : Event.view i as₀ = []) : Coincide i u.proj v.proj := by
  obtain ⟨q,n,r,p,l,_,g⟩ := a.route
  obtain ⟨J,η,⟨s⟩⟩ := inverse_image i u.proj
  let d : (SharedOpen.diagonal i).Above u.proj u.proj := ⟨J,η,s,s⟩
  rw [← g] at e
  have f := Event.view_under d (events r)
  change Event.view i _ = List.map _ (Event.view s.lift _) at f
  rw [f,List.map_eq_nil_iff] at e
  obtain ⟨b⟩ := l.no_change (s.full.le.trans (preimage_mono h)) e
  have t := s.compose b
  rw [p,Category.id_comp] at t
  exact Coincide.of_pair s t

theorem skip_to_center (a : Passage K Z u v as₀)
    [LocallyRingedSpace.IsOpenImmersion i.val] (h : range i.val.base ⊆ K)
    (e : Event.view i as₀ = a₀ :: bs₀) : Coincide i u.proj a₀.proj := by
  obtain ⟨l,m,rfl,f,_,_⟩ := List.filter_eq_cons_iff.mp e
  exact a.to_center.unchanged h (List.filter_eq_nil_iff.mpr f)

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
