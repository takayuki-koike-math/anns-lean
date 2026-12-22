module

public import ANNS.ChapterIII.SamuelMapGeometry

/-! # ANNS III.2.71–72. Local rank comparisons and the minimum on a compact set -/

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

theorem lower_of_charts (h : IsComplexManifold R) (A : FiniteIdeal R)
    (b : ∀ (m : ℕ) (Ω : Opens (H m)) (i : model Ω ⟶ R)
      [LocallyRingedSpace.IsOpenImmersion i.val], LowerRanks (ranks (A.pull i))) :
    LowerRanks (ranks A) := by
  intro x k
  let t := h.chart.patches x
  have v := b t.dim _ t.i t.center k
  simp only [ranks_pull A h] at v
  rw [← t.atCenter,← (embedding t.i).map_nhds_eq]
  exact v

theorem ranks_fixed (h : IsComplexManifold R) (v : Γ.Keeps A) (H : ℕ → ℕ) :
    Γ.Fixed {x | ranks A x = H} := by
  intro S i j hi hj t
  ext y
  change ranks A (i.val.base y) = H ↔ ranks A (j.val.base y) = H
  rw [← ranks_pull A h i,
    ← ranks_pull A h j,v t]

theorem ranks_minimum (a : PresentationOfSize A n) (l : LowerRanks (ranks A))
    (c : IsCompact K) (e : K.Nonempty) :
    ∃ H, Realized (Fin n) H ∧ K ⊆ {x | AtLeast (ranks A x) H} ∧ ∃ x ∈ K, ranks A x = H :=
  l.minimal_realized (fun x => real_at a.manifold (a.pure x) A) c e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
