module

public import ANNS.ChapterIII.SamuelDescendingNear

/-! # ANNS III.2.71–72. A uniform index on a neighborhood of each compact set -/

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

variable {E₀ : ℕ → Set R.space} {Z₁ : Set R.space}

theorem stable_compact (a : IsComplexSpace R) (h : ∀ i, AnalyticSubset R (E₀ i))
    (t₀ : Antitone E₀) (c : IsCompact K) :
    ∃ k, K ⊆ interior {x | x ∈ E₀ k → ∀ i, x ∈ E₀ i} := by
  let U (k : ℕ) := interior {x | x ∈ E₀ k → ∀ i, x ∈ E₀ i}
  have v : Monotone U := fun _ _ l => interior_mono fun _ e u => e (t₀ l u)
  apply c.elim_directed_cover U (fun _ => isOpen_interior) _ v.directed_le
  intro x _
  obtain ⟨k,e⟩ := stable_near a h t₀ x
  exact mem_iUnion.mpr ⟨k,mem_interior_iff_mem_nhds.mpr e⟩

theorem analytic_pair (a : IsComplexSpace R)
    (b₀ : AnalyticSubset R Z) (b₁ : AnalyticSubset R Z₁) :
    AnalyticSubset R (Z ∩ Z₁) :=
  Branches.analytic_all.mpr fun x =>
    Branches.Analytic.inf a (Branches.analytic_germ b₀ x) (Branches.analytic_germ b₁ x)

theorem analytic_through (a : IsComplexSpace R) (h : ∀ i, AnalyticSubset R (E₀ i))
    (k : ℕ) : AnalyticSubset R {x | ∀ i, i ≤ k → x ∈ E₀ i} := by
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    have e : {x | ∀ i, i ≤ k+1 → x ∈ E₀ i} =
        {x | ∀ i, i ≤ k → x ∈ E₀ i} ∩ E₀ (k+1) := by
      ext x
      exact ⟨fun v => ⟨fun i hi => v i (by omega),v _ le_rfl⟩,
        fun ⟨u,t⟩ i hi => (Nat.lt_or_eq_of_le hi).elim
          (fun b => u i (Nat.le_of_lt_succ b)) (fun g => g.symm ▸ t)⟩
    rw [e]
    exact analytic_pair a ih (h _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
