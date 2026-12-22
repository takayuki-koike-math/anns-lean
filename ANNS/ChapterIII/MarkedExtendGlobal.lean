module

public import ANNS.ChapterIII.MarkedExtendFinite

/-! # ANNS III.2.71–72. A global proper modification at all finitely many maximal points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

variable {t : Route q k} {H : FiniteIdeal L}

variable {i' : T ⟶ R} {j' : L ⟶ R} {Q : Set R.space}

theorem Drops.global (g : IsComplexManifold R) (a : Drops A n K)
    (v : locus A.ideal n ⊆ K) : ∃ k, Clears A n univ k := by
  obtain ⟨U,k,w,h⟩ := a
  refine ⟨k,Clears.extend (inclusion R U) g ?_ ?_⟩
  · rw [OpenLift.incl_range]
    exact v.trans w
  rwa [preimage_univ]

theorem Clears.local_iff (g : IsComplexManifold R) (u : (locus A.ideal n).Finite) :
    (∃ k, Clears A n univ k) ↔ ∀ x ∈ locus A.ideal n, Drops A n {x} := by
  constructor
  · rintro ⟨k,a⟩ x _
    exact (a.mono (subset_univ _)).drops g
  exact fun h => (Drops.finite g u h).global g subset_rfl

theorem MaximalOrder.finite_three (g : IsComplexManifold R) (w : MaximalOrder A.ideal (n+1))
    (u : (locus A.ideal (n+1)).Finite) (hd : ∀ x ∈ locus A.ideal (n+1), localDim R x ≤ 3) :
    ∃ (k : ℕ) (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A (n+1) D ∧ Steps π (locus A.ideal (n+1)) k ∧
      Over π (locus A.ideal (n+1)) ∧ IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  obtain ⟨k,v⟩ := (Clears.local_iff g u).mpr fun x hx =>
    point_three g (hd x hx) (w.exact hx)
  exact ⟨k,v.lower g w⟩

theorem MaximalOrder.discrete_three (g : IsComplexManifold R) (w : MaximalOrder A.ideal (n+1))
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), localDim R x ≤ 3) (u : IsCompact K)
    (s : ∀ x ∈ K ∩ locus A.ideal (n+1), locus A.ideal (n+1) =ᶠ[𝓝 x] ({x} : Set R.space)) :
    Drops A (n+1) K := by
  apply Marked.finite_three g _ hd (fun x _ => w x)
  apply finite_along (analytic_closed (analytic_locus g A.finite _)) u
  intro x hx
  apply isolate_of_eventually hx.2
  filter_upwards [s x hx] with y hy
  exact fun hz => hy.mp hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
