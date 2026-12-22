module

public import ANNS.ChapterIII.SyncRetainedSteps

/-! # ANNS III.2.71–72. Changing the chosen representative of a common inverse image -/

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

def diagonal (i : G ⟶ R) [h : LocallyRingedSpace.IsOpenImmersion i.val] :
    SharedOpen R R := ⟨_,i,i,h,h⟩

theorem exchange {ρ : L ⟶ R} {q : J ⟶ G} [LocallyRingedSpace.IsOpenImmersion i.val]
    (s : Square i q π) (e : (diagonal i).Above π ρ) :
    Nonempty (Square i q ρ) := by
  have a : range s.lift.val.base = range e.first.lift.val.base :=
    s.full.trans e.first.full.symm
  obtain ⟨f,hf,t⟩ := sub_open s.lift e.first.lift a.le
  have l : f ≫ e.down = q := by
    have := OpenLift.mono i
    apply (cancel_mono i).mp
    rw [Category.assoc]
    change f ≫ e.down ≫ (diagonal i).left = _
    rw [← e.first.comm,← Category.assoc,t,s.comm]
  refine ⟨⟨f ≫ e.second.lift,comp_open _ _,?_,?_⟩⟩
  · rw [Category.assoc,e.second.comm,← Category.assoc,l]
    rfl
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u,rfl⟩
      exact e.second.full.le ⟨f.val.base u,rfl⟩
    intro x hx
    obtain ⟨w,rfl⟩ := e.second.full.ge hx
    obtain ⟨u,hu⟩ := a.ge ⟨w,rfl⟩
    have d : f.val.base u = w :=
      (embedding e.first.lift).injective ((map_comp _ _ t u).trans hu)
    exact ⟨u,congrArg e.second.lift.val.base d⟩

end SharedOpen

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
