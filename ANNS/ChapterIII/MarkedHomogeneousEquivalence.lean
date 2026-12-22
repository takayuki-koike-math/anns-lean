module

public import ANNS.ChapterIII.MarkedHomogeneousIdeal

/-! # ANNS III.2.71–72. Homogenization preserves every admissible sequence and every endpoint locus. -/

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

theorem Dominates.same_sup (a : Dominates A n B m) (b : Dominates A n C m) :
    Dominates A n (B ⊔ C) m := by
  intro T π k D r f
  obtain ⟨E,u,v⟩ := a f
  obtain ⟨G,p,t⟩ := b f
  refine ⟨_,u.sup p,?_⟩
  rw [FiniteIdeal.locus_sup]
  exact subset_inter v t

theorem Dominates.multiply (a : Dominates A n B m) (b : Dominates A n C d) :
    Dominates A n (B * C) (m+d) := by
  intro T π k D r f
  obtain ⟨E,u,v⟩ := a f
  obtain ⟨G,p,t⟩ := b f
  refine ⟨_,u.mul p,?_⟩
  intro x hx
  change (E * G).atPoint x ≤ maximalIdeal (LocalRing T x) ^ (m+d)
  rw [FiniteIdeal.mul_at,pow_add]
  exact Ideal.mul_mono (v hx) (t hx)

theorem FiniteIdeal.homogenize_equiv (A : FiniteIdeal R)
    (g : IsComplexManifold R) (n : ℕ) : Equivalent (A.homogenize g n) (n+1) A (n+1) := by
  apply Dominates.antisymm (Dominates.inclusion g (Nat.succ_pos _) (A.le_homogenize g n))
  induction n generalizing A with
  | zero => exact Dominates.refl _ _
  | succ n ih =>
    rw [FiniteIdeal.homogenize]
    have a : Dominates A (n+2) (A.derived g 1) (n+1) :=
      Dominates.derivative (d := 1) g (Nat.succ_pos _) le_rfl
    have t : Dominates A (n+2) (A.derived g (n+1)) 1 := by
      rw [show n+2 = 1+(n+1) by omega]
      exact Dominates.derivative g Nat.one_pos le_rfl
    intro T π k D r f
    exact Dominates.same_sup (Dominates.refl _ _) (Dominates.multiply
      (Dominates.trans a (ih _)) t) f

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
