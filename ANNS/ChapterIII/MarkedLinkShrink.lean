module

public import ANNS.ChapterIII.MarkedLinkInitial

/-! # ANNS III.2.71–72. Invariant lifting for the terminal case and open restrictions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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
variable {Γ₀ : Comparisons S}
variable {𝒟 : σ → Set R.space} {α : Type} {𝒜 : α → Set R.space}
attribute [local instance] Axes.immersion
open Threshold
variable {u : ι → ℕ} {E₀ : Faces ι}
variable {f₀ : M.ideal.object ⟶ S} {f₁ : N.ideal.object ⟶ L}
    {a : N.ideal.object ⟶ M.ideal.object}
    {l₁ l₂ : G.ideal.object ⟶ M.ideal.object} {Δ₀ : Comparisons L}
variable {W₁ W₂ : Set S.space}

/-- Lift a lower resolution, keeping an ambient comparison family and its
compatibility with the lower comparison family. -/
def InvariantLift (Γ₀ : Comparisons S) (W : Set S.space) (P : FiniteIdeal S)
    (m : ℕ) (V₂ : Set S.space) : Prop :=
  ∀ {R : LocRingSpC} {Γ : Comparisons R} {A M C : FiniteIdeal R} {K : Set R.space} {n : ℕ}
    {ι : Type} [Fintype ι] {ℱ : ι → Set R.space}
    (f : M.ideal.object ⟶ S) [LocallyRingedSpace.IsOpenImmersion f.val],
    m = factorial (n+1) →
    CoefficientTransform A n M C → Boundary (augmented M.ideal.support ℱ) →
    C.pull M.ideal.inclusionMap = P.pull f →
    M.ideal.inclusionMap.val.base ⁻¹' K ⊆ f.val.base ⁻¹' V₂ →
    M.ideal.inclusionMap.val.base ⁻¹' selected ℱ Finset.univ ⊆ f.val.base ⁻¹' W →
    Γ.Generated → Γ.Keeps M → Linked Γ M Γ₀ f →
    EquivariantResolution Γ (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K

theorem InvariantLift.finish (e : locus P.ideal m ⊆ V₂ᶜ) : InvariantLift Γ₀ W P m V₂ := by
  intro R Γ A M C K n ι _ ℱ f hf em c _ he hk _ _ _ _
  subst m
  apply EquivariantResolution.finish
  rw [← c.image,he,P.locus_pull]
  rintro _ ⟨q,hq,rfl⟩ h
  exact e hq (hk h)

theorem InvariantLift.shrink (q : L ⟶ S) [LocallyRingedSpace.IsOpenImmersion q.val]
    (e : V₂ ⊆ range q.val.base)
    (v : InvariantLift (Γ₀.carry q) (q.val.base ⁻¹' W) (P.pull q) m (q.val.base ⁻¹' V₂)) :
    InvariantLift Γ₀ W P m V₂ := by
  intro R Γ A M C K n ι _ ℱ f hf em c b he hk hw g t l
  obtain ⟨U,hU,a,j,hj,ha,eq⟩ := narrow_slice q (hk.trans (preimage_mono e))
  let i := inclusion R U
  apply EquivariantResolution.shrink i (by dsimp only [i]; rwa [OpenLift.incl_range])
  rw [preimage_union,← FiniteIdeal.support_pull,← selected_inverse]
  refine v j em (c.restrict i) (b.augmented_restrict i) ?_ (slice_preimage ha eq hk) ?_
    (g.chart i) (t.pull g (.chart i)) (l.carry g (.chart i) ha eq)
  · rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,eq,← ha,
      FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,he]
  · rw [selected_inverse]
    exact slice_preimage ha eq hw

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
