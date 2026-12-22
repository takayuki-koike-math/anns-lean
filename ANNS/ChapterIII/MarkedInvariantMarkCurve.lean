module

public import ANNS.ChapterIII.MarkedInvariantMarkMaximal
public import ANNS.ChapterIII.MarkedCleanCurve

/-! # ANNS III.2.71–72. Equivalence of the maximal and marked cases, and unconditional resolution in dimension one. -/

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

theorem equivariant_iff (δ : Dimension.Value) :
    EquivariantMaximal δ ↔ ∀ {R : LocRingSpC} {Γ : Comparisons R} {Z : Set R.space}
      {A : FiniteIdeal R} {n : ℕ} {K : Set R.space}, Γ.Generated → FixedBoundary Γ Z →
      Γ.Keeps A → (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
      (∀ x ∈ K, A.atPoint x ≠ ⊥) → EquivariantResolution Γ Z A n K := by
  constructor
  · intro w R Γ Z A n K
    exact EquivariantMaximal.marked w
  intro w R Γ Z A n K e z v hd hc hn a
  exact w e z v hd hc hn fun x _ =>
    stalk_ne_bot (a.dense z.labelled.simple.1.1.1 A.finite) (A.ideal.finite_iff.mp A.finite x)

/-- On a manifold of dimension at most one, the whole cosupport can be used
as an invariant discrete center for a maximal-order marked ideal. -/
theorem equivariant_one : EquivariantMaximal 1 := by
  intro R Γ Z A n K _ z l hd _ hn a
  have h := z.labelled.simple.1.1.1
  have v : Dense (locus A.ideal n)ᶜ := (a.dense h A.finite).mono
    (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))
  have b := curve_stage h hd (analytic_locus h A.finite n) v
  have e := (centre_iff h A.finite b.smooth (n := n)).mpr (Subset.refl _)
  have t := (Resolution.Curve.thin (example_2_31_i h) hd b.smooth.1 v).1
  apply EquivariantResolution.blow b e (Respects.discrete v t) (l.order n)
  apply EquivariantResolution.finish
  intro x hx _
  have q : x ∈ locus A.ideal n := e.locus_up h A.finite b hx
  exact a x (locus_anti A.ideal (show n+1 ≤ n+n by omega) (e.id_add b q hx))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
