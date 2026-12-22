module

public import ANNS.ChapterIII.MarkedLiftChangePair

/-! # ANNS III.2.71–72. Construction of the local comparison after one permissible blowup. -/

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

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

/-- Lifting the two open embeddings over a common center. The distinguished
point is any point in the support of the new controlled ideal over the old one. -/
theorem EquationChange.blow (h : IsComplexManifold R) (b : Stage π Z)
    (c : EquationChange A C B M H₁ ℱ (π.val.base y))
    (a : AlongCenter A.ideal Z n) (u : AlongCenter C.ideal Z m)
    (w : AlongCenter B.ideal Z 1)
    (p : AlongCenter M.ideal Z 1) (q : AlongCenter H₁.ideal Z 1)
    (hy : y ∈ (B.up b w).ideal.support) :
    ∃ c' : EquationChange (A.up b a) (C.up b u) (B.up b w) (M.up b p) (H₁.up b q)
      (after π ℱ Z) y, ∃ d : c'.space ⟶ c.space,
        c'.left ≫ π = d ≫ c.left ∧ c'.right ≫ π = d ≫ c.right := by
  have e := c.same_preimage (Z := Z) (by rw [← locus_one]; exact w.locus_subset b.smooth.1)
  obtain ⟨L,d,⟨s⟩,⟨t⟩⟩ := common_squares b c.left c.right e
  have z := restrict_along_pair d s.comm t.comm e
  have v := fixed_along_pair d s.comm t.comm c.fixed
  have l := (v.symm.control h b (Route.chart s.lift) w).symm
  obtain ⟨r,hr⟩ := t.above (x := y) ⟨c.center,c.rPoint⟩
  have hv : r ∈ ((B.up b w).pull t.lift).ideal.support := by
    rw [FiniteIdeal.support_pull,mem_preimage,hr]
    exact hy
  exact ⟨⟨L,s.lift,t.lift,r,s.immersion,t.immersion,(l r hv).point.trans hr,hr,
    same_control h b z a a (pull_along_pair d s.comm t.comm c.first),
    same_control h b z u u (pull_along_pair d s.comm t.comm c.coeff),
    same_control h b z w w (pull_along_pair d s.comm t.comm c.last),
    same_control h b z p q (pull_along_pair d s.comm t.comm c.equation),
    same_after z (restrict_family_pair d s.comm t.comm c.labels),l⟩,d,s.comm,t.comm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
