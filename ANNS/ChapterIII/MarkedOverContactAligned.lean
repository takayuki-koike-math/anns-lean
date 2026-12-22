module

public import ANNS.ChapterIII.MarkedOverContactChart

/-! # ANNS III.2.71–72. Homogenization removes dependence on the choice of contact in the comparison condition. -/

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
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {κ : O₂ ⟶ O₁} {u₁ : O ⟶ O₂} {Z₃ : Set O₁.space} {G₂ : FiniteIdeal L}
attribute [local instance] LocalAxis.immersion
variable {c : LocalAxis A n ℱ}
attribute [local instance] Parallel.Family.open_enter Axes.immersion
variable {F₀ : Parallel.Family σ R} {u : σ → AxisWindow A n ℱ}
variable {ht : IsComplexManifold T} {X₁ : Set T.space} {𝒢 : ι → Set T.space}

namespace Bridges

/-- Glue comparisons of arbitrary local choices of maximal contact by passing
to the homogenized marked ideal on the chart space. -/
theorem over_aligned [Fintype ι] (t : Contact ht (A.pull π) n D)
    (b : Boundary (augmented D.ideal.support (inverse π ℱ)))
    (a : Γ.Keeps A) (l : Γ.Labels ℱ) (Y : Set T.space) :
    (overMap π Y).Aligned Γ
      (Comparisons.matching ((A.pull π).homogenize ht n)
        (augmented D.ideal.support (inverse π ℱ))) A ((A.pull π).homogenize ht n) n where
  equiv := by
    intro O i j u
    let _ := u.2.1
    have h := OpenRestriction.manifold j ht
    rw [over_homogenize u A n ht h]
    intro P ρ k r W
    exact ((A.pull i).homogenize_equiv h n r W).symm
  pair := by
    intro O i i' j j' u u' v s
    let _ := u.1
    let _ := u'.1
    let _ := u.2.1
    let _ := u'.2.1
    have e := v.keeps a
    have f : inverse i ℱ = inverse i' ℱ := funext fun k => v.fixed (l k)
    refine Corresponds.contact (ℱ := inverse i ℱ) (over_contact u s t) ?_
      (over_boundary u b) ?_ (over_homogenize u A n ht s) ?_ (over_labels u ℱ) ?_
    · rw [e]
      exact over_contact u' s t
    · rw [f]
      exact over_boundary u' b
    · rw [e]
      exact over_homogenize u' A n ht s
    rw [f]
    exact over_labels u' ℱ

end Bridges

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
