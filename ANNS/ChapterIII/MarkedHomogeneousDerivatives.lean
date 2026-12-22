module

public import ANNS.ChapterIII.MarkedHomogeneousEquivalence

/-! # ANNS III.2.71–72. The first derivative of a sum and estimate for products of finite ideals. -/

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

theorem diff_sup {O : Type} [CommRing O] (α : ℂ →+* O) (I J : Ideal O) :
    diff α (I ⊔ J) = diff α I ⊔ diff α J := by
  refine le_antisymm ?_ (sup_le (diff_mono _ le_sup_left) (diff_mono _ le_sup_right))
  apply diff_le (sup_le_sup (sub_diff _ _) (sub_diff _ _))
  intro x hx d
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [d.add]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (deriv_mem ha d))
    (Ideal.mem_sup_right (deriv_mem hb d))

namespace FiniteIdeal

theorem derived_first (g : IsComplexManifold R) (A : FiniteIdeal R) (x : R.space) :
    (A.derived g 1).atPoint x = diff (constants R x) (A.atPoint x) := by
  rw [derived_at,jet,jet]

theorem derived_sup (g : IsComplexManifold R) (A B : FiniteIdeal R) :
    (A ⊔ B).derived g 1 = A.derived g 1 ⊔ B.derived g 1 := by
  apply ext
  intro x
  simp only [sup_at,derived_first,diff_sup]

theorem derived_product (g : IsComplexManifold R) (A B : FiniteIdeal R) :
    (A * B).derived g 1 ≤ A * B.derived g 1 ⊔ B * A.derived g 1 := by
  intro x
  simp only [sup_at,mul_at,derived_first]
  exact diff_mul _ _ _

theorem mul_sub (A B : FiniteIdeal R) : A * B ≤ A := by
  intro x
  rw [mul_at]
  exact Ideal.mul_le_left

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
