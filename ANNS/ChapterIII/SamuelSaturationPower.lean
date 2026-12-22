module

public import ANNS.ChapterIII.SamuelSaturationQuotient

/-! # ANNS III.2.71–72. Power divisibility and cancellation on a dense complement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {e u : LocalRing R x} 
open Reduction

/-- Saturation at an exceptional equation, element by element. -/
def Saturates {B : Type} [CommRing B] (P Q : Ideal B) (ε : B) : Prop :=
  ∀ z, z ∈ Q ↔ ∃ n : ℕ, ε^n * z ∈ P

theorem power_into (h : IsComplexManifold R) (A B M : FiniteIdeal R)
    (t : ∀ z ∉ M.ideal.support, B.atPoint z ≤ A.atPoint z)
    (he : e ∈ M.atPoint x) (hu : u ∈ B.atPoint x) : ∃ n : ℕ, e^n * u ∈ A.atPoint x := by
  obtain ⟨U,hx,s,hs,rfl⟩ := (B.ideal.mem_atPoint _).mp hu
  obtain ⟨V,hv,g,hg,rfl⟩ := (M.ideal.mem_atPoint _).mp he
  apply quotient_annihilated h A hx hv s g
  intro y hy v r
  exact t _ (fun z => r ((R.value_eq_zero ⟨y,v⟩ g).mpr
    (le_maximalIdeal ((DefiningIdeal.mem_support M.ideal).mp z) (M.ideal.germ_mem v hg)))) (B.ideal.germ_mem hy hs)

theorem cancel_on_dense (h : IsComplexManifold R) (B M : FiniteIdeal R)
    (r : vanishing R B.ideal.support = B.ideal)
    (d : closure (B.ideal.support \ M.ideal.support) = B.ideal.support)
    (g : M.atPoint x = Ideal.span {e}) :
    Cancels (B.atPoint x) e := by
  obtain ⟨U,hx,s,l,t⟩ := LocalEquation.neighborhood (M.ideal.finite_iff.mp M.finite x) g
  have a (y : U) (hy : y.val ∈ B.ideal.support \ M.ideal.support) : R.value y s ≠ 0 := by
    have v := (t y).symm.trans (M.ideal.off_support hy.2)
    exact (R.value_eq_zero y s).not.mpr (fun p => p (Ideal.span_singleton_eq_top.mp v))
  intro z hz
  change e * z ∈ B.ideal.atPoint x at hz
  change z ∈ B.ideal.atPoint x
  rw [← r] at hz ⊢
  exact Along.cancel_dense (example_2_31_i h) d hx a (by rwa [l,mul_comm])

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
