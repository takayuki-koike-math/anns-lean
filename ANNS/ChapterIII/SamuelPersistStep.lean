module

public import ANNS.ChapterIII.SamuelPersistLower

/-! # ANNS III.2.71–72. Passing from a compact minimum to a uniform neighborhood -/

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

variable {c₀ k₀ : ℕ} {ε : LocalRing T y}
variable {Δ₁ : Comparisons T} {Γ₁ : Comparisons S}
open MinimalAmbient

theorem first_zero (a : PresentationOfSize A m)
    (b₀ : AtLeast (ranks A x) H₀) (e : x ∈ locus A.ideal 2) : H₀ 1 = 0 := by
  have z : ranks A x 0 = 0 :=
    (order_at a.manifold A x 0).mpr (locus_anti A.ideal (by decide : 1 ≤ 2) e)
  have z' : ranks A x 1 = 0 := (order_at a.manifold A x 1).mpr e
  have h : H₀ 0 ≤ ranks A x 0 := atLeast_iff.mp b₀ 0 (by simp)
  have g : H₀ 1 ≤ ranks A x 1 := by
    apply atLeast_iff.mp b₀
    intro i l
    have : i = 0 := by omega
    subst i
    omega
  omega

/-- Uniform in all compact subsets and all allowed comparisons. -/
def FromProfile (m : ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ {R : LocRingSpC} {A : FiniteIdeal R} {Γ : Comparisons R} {K : Set R.space},
    PresentationOfSize A m → Γ.Generated → Γ.Keeps A → IsCompact K →
    K ⊆ {x | AtLeast (ranks A x) H} → Lowering Γ A K

theorem PersistsHigh.step (p₀ : PersistsHigh) (iw : After m H₀) :
    FromProfile m H₀ := by
  intro R A Γ K a g z c j
  by_cases e : locus A.ideal 2 ⊆ Kᶜ
  · exact .finish e
  obtain ⟨x,hx,t⟩ := not_subset.mp e
  have u₀ := first_zero a (j (not_not.mp t)) hx
  obtain ⟨k,U,l,v⟩ := choose_bounds a c j
  let i := inclusion R U
  have r : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact l
  exact .shrink i r (p₀.lowering (a.pull i) (g.chart i) (z.pull g (.chart i))
    (compact_preimage_open i r c) u₀ v iw)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
