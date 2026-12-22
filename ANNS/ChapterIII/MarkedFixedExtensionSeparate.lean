module

public import ANNS.ChapterIII.MarkedFixedExtensionCondition

/-! # ANNS III.2.71–72. After separating one old label continue with fewer old labels. -/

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
variable {Y₀ : Set R.space}
variable {Φ : InvariantCondition}

theorem SolvesFixed.zero
    (w : ∀ {R : LocRingSpC} {Γ : Comparisons R} {Y K : Set R.space}
      {A : FiniteIdeal R} {n : ℕ},
      FixedBoundary Γ Y → Γ.Generated → Γ.Keeps A → Φ R Γ Y A n → (∀ x, localDim R x ≤ δ) →
        IsCompact K → 0 < n → EquivariantResolution Γ Y A n K) : SolvesFixed Φ δ 0 := by
  intro R Γ Y Z K A n v g u p hd hc hn
  obtain rfl := v.geometry.zero
  exact w v.inner g u p hd hc hn

theorem SolvesFixed.after_separation (s : Stable Φ) (w : SolvesFixed Φ δ k)
    (v : FixedExtension Γ Y₁ k Z) (l : Γ.Generated) (u : Γ.Keeps A) (t : Φ R Γ Y₁ A n)
    (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K) (hn : 0 < n)
    (hh : IsClosed W₀) (e : locus A.ideal n ∩ W₀ ⊆ Kᶜ) :
    EquivariantResolution Γ (W₀ ∪ Z) A n K := by
  have g := v.geometry.outer.simple.1.1.1
  let U : Opens R.space :=
    ⟨_,((analytic_closed (analytic_locus g A.finite n)).inter hh).isOpen_compl⟩
  let i := inclusion R U
  have h : K ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact fun _ hx he => e he hx
  apply EquivariantResolution.shrink i h
  rw [preimage_union]
  have d : ∀ y, localDim (R.restrict U) y ≤ δ := by
    intro y
    rw [← Dimension.open_eq i]
    exact hd _
  have p := w (v.pull l i) (l.chart i) (u.pull l (.chart i))
    (s.restrict t l v.inner u i) d (compact_preimage_open i h hc) hn
  apply p.away (v.geometry.outer.pull i) (hh.preimage i.val.base.hom.continuous)
  rw [A.locus_pull]
  exact disjoint_left.mpr fun y ha hw => y.property ⟨ha,hw⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
