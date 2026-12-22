module

public import ANNS.ChapterIII.SyncFits
public import ANNS.ChapterIII.MarkedInvariantMarkResidual

/-! # ANNS III.2.71–72. Composition of admissible histories with specified ordered boundaries -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1320000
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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}

/-- An invariant admissible history over K, before imposing a condition
on the final marked ideal. -/
structure History (Γ : Comparisons R) (h : IsComplexManifold R) (Z K : Set R.space)
    (r : Route π k) : Prop where
  retains : Retains r K
  invariant : r.Invariant Γ
  fits : Fits r h Z

namespace History

theorem chart (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (v : K ⊆ range π.val.base) : History Γ h Z K (.chart π) :=
  ⟨v,trivial,trivial⟩

theorem blow (b : Stage π U) (w : Γ.Fixed U) (v : Respects R Z U) :
    History Γ h Z K (.blow b) := ⟨trivial,w,v⟩

theorem comp (x : History Γ h Z K r)
    (p : History (Γ.carry π) (r.manifold h) (r.boundary h Z) (π.val.base ⁻¹' K) t) :
    History Γ h Z K (r.comp t) :=
  ⟨x.retains.comp p.retains,Route.Invariant.comp x.invariant p.invariant,x.fits.comp p.fits⟩

theorem mono {V₀ : Set R.space} (x : History Γ h Z K r) (w : U ⊆ Z) (v : V₀ ⊆ K) :
    History Γ h U V₀ r := ⟨x.retains.mono v,x.invariant,x.fits.mono w⟩

theorem compact (x : History Γ h Z K r) (c : IsCompact K) : IsCompact (π.val.base ⁻¹' K) :=
  x.retains.compact c

theorem generated (x : History Γ h Z K r) (e : Γ.Generated) : (Γ.carry π).Generated :=
  Route.Invariant.generated x.invariant e h

theorem keeps (x : History Γ h Z K r) (e : Γ.Generated) (w : Γ.Keeps A)
    (p : r.Follow A n C) : (Γ.carry π).Keeps C :=
  Route.Invariant.keeps x.invariant e h w p

theorem bound (_x : History Γ h Z K r) {d : Dimension.Value}
    (u : ∀ x, Dimension.localDim R x ≤ d) : ∀ y, Dimension.localDim T y ≤ d := by
  intro y
  rw [r.localDim h y]
  exact u _

theorem boundary (x : History Γ h (covered α) K r) (e : Γ.Generated)
    (p : OrderedBoundary Γ α) :
    OrderedBoundary (Γ.carry π) (record r α) ∧
    covered (record r α) = r.boundary h (covered α) :=
  p.carry e x.invariant x.fits

theorem join (x : History Γ h (covered α) K r) (e : Γ.Generated)
    (p : OrderedBoundary Γ α)
    (v : History (Γ.carry π) (r.manifold h) (covered (record r α)) (π.val.base ⁻¹' K) t) :
    History Γ h (covered α) K (r.comp t) := by
  rw [(x.boundary e p).2] at v
  exact x.comp v

end History

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
