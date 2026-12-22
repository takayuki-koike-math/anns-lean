module

public import ANNS.ChapterIII.SamuelUniformSmall

/-! # ANNS III.2.71–72. Rank upper bounds are analytic conditions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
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

theorem rank_subset (h : IsComplexManifold R) (A : FiniteIdeal R) (k m : ℕ) :
    {x | ranks A x k ≤ m} = (minorSheaf h A k (m+1) ((m+1)*k)).ideal.support := by
  rw [← locus_one]
  ext x
  let _ := ((corollary_2_5 h).2 x).1
  obtain ⟨d,⟨w⟩⟩ := maximal_frame h x
  let w₁ : Axes (constants R x) (Fin d) := ⟨w,complex_residue _ _⟩
  change profile (constants R x) (A.atPoint x) k ≤ m ↔ (minorSheaf h A k (m+1) ((m+1)*k)).atPoint x ≤ _ ^ 1
  rw [minorSheaf_at,pow_one,minorIdeal_small w₁ MonomialOrder.lex,Nat.lt_succ_iff]

theorem analytic_rank (h : IsComplexManifold R) (A : FiniteIdeal R) (k m : ℕ) :
    AnalyticSubset R {x | ranks A x k ≤ m} := by
  rw [rank_subset h]
  exact analytic_support _ (minorSheaf h A k (m+1) ((m+1)*k)).finite

theorem analytic_bounds (h : IsComplexManifold R) (A : FiniteIdeal R) (H₀ : ℕ → ℕ) :
    AnalyticSubset R {x | ∀ i, ranks A x i ≤ H₀ i} :=
  analytic_tests (example_2_31_i h) (fun i => analytic_rank h A i (H₀ i))

theorem compact_bounds (h : IsComplexManifold R) (A : FiniteIdeal R) (H₀ : ℕ → ℕ)
    (c : IsCompact K) :
    ∃ k, K ⊆ interior {x | (∀ i, i ≤ k → ranks A x i ≤ H₀ i) → ∀ i, ranks A x i ≤ H₀ i} :=
  uniform_tests (example_2_31_i h) (fun i => analytic_rank h A i (H₀ i)) c

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
