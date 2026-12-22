module

public import ANNS.ChapterIII.SamuelUniformWindow

/-! # ANNS III.2.71–72. A common finite test for equality at the minimum near a compact set -/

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

structure RankBounds (A : FiniteIdeal R) (m : ℕ) (H : ℕ → ℕ) (k : ℕ) : Prop where
  window : Window (Fin m) H k
  lower : ∀ x, AtLeast (ranks A x) H
  exact_at : ∀ x, (∀ i, i ≤ k → H i = ranks A x i) → ranks A x = H

theorem choose_bounds (a : PresentationOfSize A m) (c : IsCompact K)
    (u : K ⊆ {x | AtLeast (ranks A x) H₀}) :
    ∃ (k : ℕ) (U : Opens R.space), K ⊆ U ∧ RankBounds (A.pull (inclusion R U)) m H₀ k := by
  obtain ⟨d,w⟩ := window (Fin m) H₀
  obtain ⟨b,hb⟩ := compact_bounds a.manifold A H₀ c
  let U : Opens R.space := ⟨{x | AtLeast (ranks A x) H₀} ∩
    interior {x | (∀ i, i ≤ b → ranks A x i ≤ H₀ i) → ∀ i, ranks A x i ≤ H₀ i},
    (lower_open a H₀).inter isOpen_interior⟩
  refine ⟨max d b,U,subset_inter u hb,w.enlarge (le_max_left _ _),?_,?_⟩
  · intro x
    rw [ranks_pull A a.manifold]
    exact x.property.1
  · intro x e
    rw [ranks_pull A a.manifold] at e ⊢
    refine AtLeast.equal x.property.1 ?_
    have t : (∀ i, i ≤ b → ranks A x.val i ≤ H₀ i) → ∀ i, ranks A x.val i ≤ H₀ i :=
      interior_subset x.property.2
    exact t fun i l => (e i (l.trans (le_max_right _ _))).symm.le

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
