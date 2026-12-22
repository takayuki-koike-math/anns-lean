module

public import ANNS.ChapterIII.MarkedEquivariantBind
public import ANNS.ChapterIII.MarkedDropAdjoin

/-! # ANNS III.2.71–72. The invariant marked ideals are closed under the companion and boundary operations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

namespace Comparisons.Keeps

theorem one (Γ : Comparisons R) : Γ.Keeps 1 := by
  intro S i j _ _ _
  rw [FiniteIdeal.pull_one,FiniteIdeal.pull_one]

theorem mul (a : Γ.Keeps A) (b : Γ.Keeps B) : Γ.Keeps (A*B) := by
  intro S i j _ _ e
  rw [FiniteIdeal.pull_mul,FiniteIdeal.pull_mul,a e,b e]

theorem sup (a : Γ.Keeps A) (b : Γ.Keeps B) : Γ.Keeps (A⊔B) := by
  intro S i j _ _ e
  rw [FiniteIdeal.pull_sup,FiniteIdeal.pull_sup,a e,b e]

theorem pow (a : Γ.Keeps A) (n : ℕ) : Γ.Keeps (A^n) := by
  intro S i j _ _ e
  rw [FiniteIdeal.pull_pow,FiniteIdeal.pull_pow,a e]

theorem mix (a : Γ.Keeps A) (b : Γ.Keeps B) (n m : ℕ) : Γ.Keeps (A.mix n B m) :=
  sup (pow a _) (pow b _)

theorem joint (a : Γ.Keeps A) (b : Γ.Keeps B) (n : ℕ) : Γ.Keeps (A.joint n B) :=
  sup a (pow b _)

theorem order (a : Γ.Keeps A) (n : ℕ) : Γ.Fixed (locus A.ideal n) := by
  intro S i j _ _ e
  rw [← FiniteIdeal.locus_pull,← FiniteIdeal.locus_pull,a e]

theorem support (a : Γ.Keeps A) : Γ.Fixed A.ideal.support := by
  rw [← locus_one]
  exact a.order _

end Comparisons.Keeps

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
