module

public import ANNS.ChapterIII.SyncProjectedRun

/-! # ANNS III.2.71–72. Order of all visible smoothing stages independent of the starting bound -/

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
variable {α : SheetPresentation n R P} {β : SheetPresentation n S Q}
    {α₁ : SheetPresentation n T U} {β₁ : SheetPresentation n L V}
    {α₂ : SheetPresentation n N X} {β₂ : SheetPresentation n O Y}
    {I : Set P.space} {J₀ : Set Q.space}
variable {u₀ : Sequence P U} {v₀ : Sequence Q V}
    {u₂ : Sequence U X} {v₂ : Sequence V Y}

namespace ProjectedRun

theorem same (v : ProjectedRun n u₀ I) (u : ProjectedRun n v₀ J₀)
    (f : z.FitsIn I J₀) : Stagewise z u₀.route v₀.route := by
  induction n generalizing P Q with
  | zero =>
    obtain ⟨_,_,i,hi,rfl,_⟩ := v
    obtain ⟨_,_,j,hj,rfl,_⟩ := u
    exact Stagewise.charts z i j
  | succ n ih =>
    obtain ⟨_,_,_,_,rfl,a,t⟩ := v
    obtain ⟨_,_,_,_,rfl,b,s⟩ := u
    obtain ⟨e⟩ := a.forget.compare b.forget f
    exact (a.compare b f).comp e (ih t s (e.fits f))

theorem above (v : ProjectedRun n u₀ I) (u : ProjectedRun m v₀ J₀)
    (f : z.FitsIn I J₀) (h : m ≤ n) : Stagewise z u₀.route v₀.route := by
  induction n generalizing P with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact v.same u f
  | succ n ih =>
    rcases h.eq_or_lt with rfl|h
    · exact v.same u f
    obtain ⟨_,_,_,_,rfl,a,t⟩ := v
    have b : m ≤ n := Nat.le_of_lt_succ h
    have g := u.forget.bound.mono b
    obtain ⟨e⟩ := a.forget.omit_left g f
    exact Stagewise.first (a.higher g f) e (ih t (f.left e) b)

theorem compare (v : ProjectedRun n u₀ I) (u : ProjectedRun m v₀ J₀)
    (f : z.FitsIn I J₀) : Stagewise z u₀.route v₀.route := by
  rcases le_total m n with h|h
  · exact v.above u f h
  exact (u.above v f.flip h).flip

end ProjectedRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
