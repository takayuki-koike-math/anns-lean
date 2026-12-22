module

public import ANNS.ChapterIII.MarkedHomogeneousLast
public import ANNS.ChapterIII.MarkedGlobalContactPreserved

/-! # ANNS III.2.71–72. The homogenized ideal absorbs all weighted derivatives up to the mark. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

namespace FiniteIdeal

/-- Each higher derivative, multiplied by its power of the tangent
ideal, belongs to the original homogenized ideal. -/
theorem homogenize_absorb (A : FiniteIdeal R) (g : IsComplexManifold R)
    (n j : ℕ) (h : j ≤ n) :
    (A.homogenize g n).derived g j * A.derived g n ^ j ≤ A.homogenize g n := by
  induction j generalizing A n with
  | zero => rw [derived_zero,pow_zero,mul_one]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      let B := A.derived g 1
      let T := A.derived g (n+1)
      have e : (B.homogenize g n).derived g j * T ^ j ≤ B.homogenize g n := by
        have p := ih B n (Nat.le_of_succ_le_succ h)
        rw [show B.derived g n = T from A.last_derivative g n] at p
        exact p
      have v : (A.homogenize g (n+1)).derived g (j+1) ≤
          (B.homogenize g n).derived g j := by
        rw [← (A.homogenize g (n+1)).last_derivative g j]
        exact derived_le g (A.first_homogenize_le g n) j
      rw [pow_succ,← mul_assoc]
      have a := (mul_le (C := T ^ j) v le_rfl).trans e
      apply (mul_le (C := T) a le_rfl).trans
      change (B.homogenize g n) * T ≤ A ⊔ (B.homogenize g n) * T
      exact le_sup_right

theorem homogenize_contact (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    Contact g (A.homogenize g n) n M ↔ Contact g A n M := by
  have h := A.homogenize_last g n
  constructor
  · intro w
    exact ⟨w.toSimpleEquation,h ▸ w.inside⟩
  intro w
  exact ⟨w.toSimpleEquation,h.symm ▸ w.inside⟩

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
