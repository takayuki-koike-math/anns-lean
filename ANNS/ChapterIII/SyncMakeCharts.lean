module

public import ANNS.ChapterIII.SyncCompactCharts

/-! # ANNS III.2.71–72. Exact factorizations on compact interiors -/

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
attribute [local instance] LocalBlowups.Chart.opened
variable {C₀ D₀ : LocalBlowups.Chart Z} {σ : L ⟶ R}
    {A₀ : DefiningIdeal R} {c₀ d₀ : Compacts R.space}
    {P₁ : Compacts R.space → LocRingSpC} {f₀ : ∀ c, P₁ c ⟶ R}
    {M₁ : Compacts R.space → LocalBlowups.Chart Z}

theorem Within.piece (v : Within r Z) (x : Retains r K)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R Z) (u : Dense Zᶜ) :
    ∃ C : LocalBlowups.Chart Z, (C.region : Set R.space) = interior K ∧
      Nonempty (Square C.incl C.proj π) ∧ Steps C.proj (C.incl.val.base ⁻¹' Z) k := by
  let i := inclusion R (⟨interior K,isOpen_interior⟩ : Opens R.space)
  have e : range i.val.base = interior K := OpenLift.incl_range _ _
  obtain ⟨T,p,d,a⟩ := v.steps x h hr (e.le.trans interior_subset)
  have t := a.over (analytic_preimage w i) (u.preimage (OpenLift.incl_open R _).base_open.isOpenMap)
  exact ⟨⟨_,T,i,p,inferInstance,t⟩,e,d,a⟩

namespace CompactCharts

theorem build (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R Z) (u : Dense Zᶜ)
    (a : ∀ c : Compacts R.space, ∃ (k : ℕ) (r : Route (f₀ c) k),
      Retains r (c : Set R.space) ∧ Within r Z)
    (b : ∀ (c d : Compacts R.space) (z : SharedOpen R R),
      z.FitsIn c d → Nonempty (z.Above (f₀ c) (f₀ d))) :
    ∃ M : Compacts R.space → LocalBlowups.Chart Z, CompactCharts f₀ M ∧
      ∀ c, ∃ k, Steps (M c).proj ((M c).incl.val.base ⁻¹' Z) k := by
  choose k r x y using a
  choose M e t l using fun i => (y i).piece (x i) h hr w u
  exact ⟨M,⟨e,t,b⟩,fun c => ⟨k c,l c⟩⟩

theorem smooth (a : CompactCharts f₀ M₁) (g : ∀ i, IsComplexManifold (P₁ i))
    (i : Compacts R.space) : IsComplexManifold (M₁ i).top := by
  obtain ⟨d⟩ := a.square i
  exact manifold d.lift (g i)

end CompactCharts

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
