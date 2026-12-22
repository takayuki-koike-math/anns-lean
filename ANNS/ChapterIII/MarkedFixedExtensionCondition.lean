module

public import ANNS.ChapterIII.MarkedFixedExtensionSelection

/-! # ANNS III.2.71–72. Resolving in the presence of old labels and ignoring those disjoint from the order locus. -/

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

theorem EquivariantResolution.away (v : EquivariantResolution Γ Z A n K)
    (u : Labelled R Z) (c : IsClosed W₀) (h : Disjoint (locus A.ideal n) W₀) :
    EquivariantResolution Γ (W₀ ∪ Z) A n K := by
  induction v with
  | finish e => exact .finish e
  | @shrink R T Γ Z K A n i hi e _ ih =>
    apply EquivariantResolution.shrink i e
    rw [preimage_union]
    apply ih (u.pull i) (c.preimage i.val.base.hom.continuous)
    rw [A.locus_pull]
    exact disjoint_left.mpr fun _ ha hw => disjoint_left.mp h ha hw
  | @blow R T Γ Z K F A n π b a w t _ ih =>
    have g := u.simple.1.1.1
    have p := (centre_iff g A.finite b.smooth).mp a
    apply EquivariantResolution.blow b a (u.away w c (h.mono_left p)) t
    rw [union_assoc,preimage_union]
    apply ih (u.next b w) (c.preimage π.val.base.hom.continuous)
    exact disjoint_left.mpr fun _ ha hw =>
      disjoint_left.mp h (a.locus_up g A.finite b ha) hw

abbrev InvariantCondition := (R : LocRingSpC) → Comparisons R →
  Set R.space → FiniteIdeal R → ℕ → Prop

structure Stable (Φ : InvariantCondition) : Prop where
  restrict : ∀ {R T : LocRingSpC} {Γ : Comparisons R} {Z : Set R.space}
    {A : FiniteIdeal R} {n : ℕ}, Φ R Γ Z A n → Γ.Generated → FixedBoundary Γ Z →
      Γ.Keeps A → ∀ (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
        Φ T (Γ.carry i) (i.val.base ⁻¹' Z) (A.pull i) n
  transform : ∀ {R T : LocRingSpC} {Γ : Comparisons R} {Z W : Set R.space}
    {A : FiniteIdeal R} {n : ℕ} {π : T ⟶ R}, Φ R Γ Z A n → Γ.Generated →
      FixedBoundary Γ Z → Γ.Keeps A → ∀ (b : Stage π W) (a : AlongCenter A.ideal W n),
        Respects R Z W → Γ.Fixed W →
        Φ T (Γ.carry π) (π.val.base ⁻¹' (Z ∪ W)) (A.up b a) n

def SolvesFixed (Φ : InvariantCondition) (δ : Dimension.Value) (k : ℕ) : Prop :=
  ∀ {R : LocRingSpC} {Γ : Comparisons R} {Y Z K : Set R.space} {A : FiniteIdeal R} {n : ℕ},
    FixedExtension Γ Y k Z → Γ.Generated → Γ.Keeps A → Φ R Γ Y A n →
      (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n → EquivariantResolution Γ Z A n K

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
