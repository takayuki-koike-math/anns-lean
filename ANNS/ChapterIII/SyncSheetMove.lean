module

public import ANNS.ChapterIII.SyncTraceNear

/-! # ANNS III.2.71–72. Projections of strict transforms through changes of presentation -/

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
variable {p : A.carrierSpace ⟶ P} {q₀ : B.carrierSpace ⟶ Q}
    {p₁ : A₁.carrierSpace ⟶ U} {q₁ : B₁.carrierSpace ⟶ V}
    {x : A.carrierSpace.space} {y : B.carrierSpace.space}
    {x₁ : A₁.carrierSpace.space} {y₁ : B₁.carrierSpace.space}
    {c : SharedOpen A.carrierSpace B.carrierSpace}

structure SheetMove (π : T ⟶ R) (φ : U ⟶ P)
    (p : A.carrierSpace ⟶ P) (p₁ : A₁.carrierSpace ⟶ U) where
  down : A₁.carrierSpace ⟶ A.carrierSpace
  embed : down ≫ A.embed = A₁.embed ≫ π
  comm : p₁ ≫ φ = down ≫ p
  unique : ∀ {x y}, down.val.base x = down.val.base y → p₁.val.base x = p₁.val.base y → x = y
  high : locus A₁.ideal 2 ⊆ π.val.base ⁻¹' locus A.ideal 2

namespace SheetMove

def stay (p : A.carrierSpace ⟶ P) : SheetMove (𝟙 R) (𝟙 P) p p :=
  ⟨𝟙 _, by rw [Category.comp_id,Category.id_comp], by rw [Category.comp_id,Category.id_comp],
    fun h _ => h, Subset.rfl⟩

def of_lift {g : A₁.carrierSpace ⟶ A.carrierSpace}
    (v : OpenSheets.Lift p φ g F p₁)
    (i : g ≫ A.embed = A₁.embed ≫ π)
    (h : locus A₁.ideal 2 ⊆ π.val.base ⁻¹' locus A.ideal 2) : SheetMove π φ p p₁ :=
  ⟨g,i,v.comm,fun e t => v.unique e t,h⟩

theorem dense_of_lift {g : A₁.carrierSpace ⟶ A.carrierSpace}
    (v : OpenSheets.Lift p φ g F p₁) :
    Dense ((p₁ ≫ φ).val.base ⁻¹' Fᶜ) := by
  rw [v.comm]
  exact v.top.over.dense

theorem carries (v : SheetMove π φ p p₁) (h : A₁.embed.val.base x₁ ∈ locus A₁.ideal 2) :
    A.embed.val.base (v.down.val.base x₁) ∈ locus A.ideal 2 := by
  rw [map_comp _ _ v.embed]
  exact v.high h

theorem lower_pair (v : SheetMove π φ p p₁) (u : SheetMove ρ ψ q₀ q₁)
    (e : z.Above φ ψ) (t : e.upper.Matches (p₁.val.base x₁) (q₁.val.base y₁)) :
    z.Matches (p.val.base (v.down.val.base x₁)) (q₀.val.base (u.down.val.base y₁)) := by
  rw [map_comp _ _ v.comm.symm,map_comp _ _ u.comm.symm]
  exact e.lower t

end SheetMove

theorem SharedOpen.Matches.unique {r : R.space} {s t : S.space}
    (e : w.Matches r s) (h : w.Matches r t) : s = t := by
  obtain ⟨x,hx,rfl⟩ := e
  obtain ⟨y,hy,rfl⟩ := h
  exact congrArg _ ((embedding w.left).injective (hx.trans hy.symm))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
