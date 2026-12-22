module

public import ANNS.ChapterIII.MarkedBridgeStepCover

/-! # ANNS III.2.71–72. Descent along a finite sequence of equivariant open restrictions and blow-ups. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {κ : O₂ ⟶ O₁} {u₁ : O ⟶ O₂} {Z₃ : Set O₁.space} {G₂ : FiniteIdeal L}

namespace Bridges

def Descends (Δ : Comparisons T) (X : Set T.space) (D : FiniteIdeal T)
    (k : ℕ) (Y : Set T.space) : Prop :=
  ∀ {R : LocRingSpC} {ℬ : Bridges R T} {Γ : Comparisons R} {Z K : Set R.space}
    {A : FiniteIdeal R} {n : ℕ}, k = n+1 → IsComplexManifold R → Labelled T X →
    Γ.Generated → Γ.Keeps A → ℬ.Aligned Γ Δ A D n →
    ℬ.Covers (locus A.ideal (n+1)) → ℬ.MapsInto Z X → ℬ.MapsInto K Y →
    EquivariantResolution Γ Z A (n+1) K

theorem descends (u : EquivariantResolution Δ₁ X D k Y) : Descends Δ₁ X D k Y := by
  induction u with
  | @finish T Δ X Y D k e =>
    intro R ℬ Γ Z K A n eq h z g a v c m y
    subst k
    apply EquivariantResolution.finish
    intro x hx w
    obtain ⟨N,i,j,r,t,rfl⟩ := c _ hx
    exact e ((v.loci r).le (show t ∈ i.val.base ⁻¹' locus A.ideal (n+1) from hx))
      (y r (show t ∈ i.val.base ⁻¹' K from w))
  | @shrink T L Δ X Y D k β hb p _ ih =>
    intro R ℬ Γ Z K A n eq h z g a v c m y
    subst k
    obtain ⟨S,α,ha,hk,t⟩ := (c.mono (show locus A.ideal (n+1) ∩ K ⊆ _ from inter_subset_left)).shrink
      (analytic_closed (analytic_locus h A.finite _)) y β p
    apply EquivariantResolution.shrink α hk
    refine ih rfl (OpenRestriction.manifold α h) (z.pull β) (g.chart α)
      (a.pull g (.chart α)) (v.chart α β) ?_ (m.above α β) (y.above α β)
    rwa [FiniteIdeal.locus_pull]
  | @blow T L Δ X Y F D k β t d w p _ ih =>
    intro R ℬ Γ Z K A n eq h z g a v c m y
    subst k
    have ht := z.simple.1.1.1
    obtain ⟨r,l,o,f,S,α,b⟩ := v.descend h ht a z c m t d w p
    apply EquivariantResolution.blow b f o l
    exact ih rfl (RegularCenter.manifold h b) (z.next t w) (g.blow h b l)
      (a.up g h b l f) (v.blow h ht g r b t f d) (c.transform r h b t f)
      (MapsInto.above (m.union r.maps) α β) (y.above α β)

end Bridges

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
