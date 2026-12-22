module

public import ANNS.ChapterIII.SyncSharedOpen

/-! # ANNS III.2.71–72. Full restrictions along open embeddings -/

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

namespace SharedOpen

theorem flip_matches {x : R.space} {y : S.space} :
    w.flip.Matches y x ↔ w.Matches x y :=
  exists_congr fun _ => and_comm

theorem FitsIn.flip (u : w.FitsIn K E) : w.flip.FitsIn E K := u.symm

theorem FitsIn.mono (u : w.FitsIn K E) (h : K ⊆ Z) (g : E ⊆ W) :
    w.FitsIn Z W := ⟨u.1.trans h,u.2.trans g⟩

def unchanged (i : G ⟶ R) [h : LocallyRingedSpace.IsOpenImmersion i.val] :
    Square i (𝟙 G) (𝟙 R) where
  lift := i
  immersion := h
  comm := by rw [Category.comp_id,Category.id_comp]
  full := rfl

theorem factor (i : G ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (u : range i.val.base ⊆ range π.val.base) : Nonempty (Square i (𝟙 G) π) := by
  obtain ⟨f,hf,e⟩ := sub_open i π u
  refine ⟨⟨f,hf,by rw [e,Category.id_comp],?_⟩⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,(map_comp _ _ e y).symm⟩
  rintro ⟨y,t⟩
  exact ⟨y,(embedding π).injective ((map_comp _ _ e y).trans t)⟩

def stay (w : SharedOpen R S) : w.Above (𝟙 R) (𝟙 S) :=
  ⟨w.base,𝟙 w.base,unchanged w.left,unchanged w.right⟩

theorem chart_left [LocallyRingedSpace.IsOpenImmersion π.val]
    (h : range w.left.val.base ⊆ range π.val.base) : Nonempty (w.Above π (𝟙 S)) := by
  obtain ⟨d⟩ := factor w.left π h
  exact ⟨⟨w.base,𝟙 w.base,d,unchanged w.right⟩⟩

theorem blow (v : Stage π Z) (u : Stage ρ W)
    (e : w.left.val.base ⁻¹' Z = w.right.val.base ⁻¹' W) :
    Nonempty (w.Above π ρ) := by
  obtain ⟨G,p,⟨D⟩,⟨E⟩⟩ := Pairs.common v u e
  exact ⟨⟨G,p,D,E⟩⟩

theorem away (v : Stage π Z) (e : w.left.val.base ⁻¹' Z = ∅) :
    Nonempty (w.Above π (𝟙 S)) := by
  obtain ⟨G,p,⟨D⟩⟩ := inverse_image w.left π
  have t := OpenRestriction.modification D v.over
  rw [e] at t
  obtain ⟨E⟩ := Square.over_id w.right t
  exact ⟨⟨G,p,D,E⟩⟩

end SharedOpen

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
