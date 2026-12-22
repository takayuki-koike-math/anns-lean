module

public import ANNS.ChapterIII.SyncIncluded

/-! # ANNS III.2.71–72. The interiors of compacta give directed charts -/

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

structure CompactCharts (f : ∀ c, P₁ c ⟶ R)
    (M : Compacts R.space → LocalBlowups.Chart Z) : Prop where
  region : ∀ c, ((M c).region : Set R.space) = interior (c : Set R.space)
  square : ∀ c, Nonempty (Square (M c).incl (M c).proj (f c))
  shared : ∀ (c d : Compacts R.space) (w : SharedOpen R R),
    w.FitsIn c d → Nonempty (w.Above (f c) (f d))

namespace CompactCharts

theorem included (a : CompactCharts f₀ M₁) (h : c₀ ≤ d₀) : (M₁ c₀).Included (M₁ d₀) := by
  have s : (M₁ c₀).region ≤ (M₁ d₀).region := by
    change ((M₁ c₀).region : Set R.space) ⊆ ((M₁ d₀).region : Set R.space)
    rw [a.region,a.region]
    exact interior_mono h
  have l : range (M₁ c₀).incl.val.base ⊆ (c₀ : Set R.space) := (a.region c₀).le.trans interior_subset
  obtain ⟨e⟩ := a.shared c₀ d₀ (SharedOpen.diagonal (M₁ c₀).incl) ⟨l,l.trans h⟩
  exact from_shared (a.square _).some (a.square _).some s e

theorem compatible (a : CompactCharts f₀ M₁) : Compatible M₁ :=
  fun i j => ⟨i ⊔ j,a.included le_sup_left,a.included le_sup_right⟩

theorem covers (a : CompactCharts f₀ M₁) (h : IsComplexSpace R) : Covers M₁ := by
  let _ := remark_2_30 h
  intro x
  obtain ⟨C,hC,v⟩ := exists_compact_mem_nhds (show R.space from x)
  exact ⟨⟨C,hC⟩,(a.region _).ge (mem_interior_iff_mem_nhds.mpr v)⟩

end CompactCharts

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
