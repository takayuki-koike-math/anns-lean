module

public import ANNS.ChapterIII.MarkedEquivariantExceptional

/-! # ANNS III.2.71–72. Retaining the invariant invertible factor after the companion step. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

theorem ResidualBound.invariant_factor (a : ResidualBound (M*B) n B m)
    (g : IsComplexManifold R) (p : Modules.Invertible M.ideal.asModule)
    (w : M.ideal.support ⊆ Z) (l : Γ.Generated) (c : Γ.Keeps M)
    (v : r.Invariant Γ) (f : r.Follow (M*B) n D) (u : r.Follow B m E) :
    ∃ N : FiniteIdeal T, Modules.Invertible N.ideal.asModule ∧
      N.ideal.support ⊆ r.boundary g Z ∧ (Γ.carry π).Keeps N ∧ D=N*E := by
  rcases le_total m n with h|h
  · obtain ⟨N,t,e⟩ := a.split_le g f u h
    exact ⟨N,t.invertible g p,((t.support_sub g).trans (preimage_mono w)).trans subset_union_left,
      v.keeps l g c t,e⟩
  refine ⟨_,FiniteIdeal.mul_invertible ((r.zero M).invertible g p)
    (FiniteIdeal.pow_invertible (r.exceptional_line g) (m-n)),?_,?_,u.factor_lower g h f⟩
  · rw [FiniteIdeal.support_mul,FiniteIdeal.support_pull]
    exact union_subset_union (preimage_mono w) (FiniteIdeal.support_pow_sub _ _)
  exact Comparisons.Keeps.mul (c.pull l r) (Comparisons.Keeps.pow (v.exceptional l g) _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
