module

public import ANNS.ChapterIII.MarkedCartierStage

/-! # ANNS III.2.71–72. Descent of the uniform bound by dividing at the high order boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
open Components
variable {W K : Set R.space}

namespace BoundaryBound

theorem lower (g : IsComplexManifold R) (h : BoundaryBound A n K (k+1))
    (b : Stage (𝟙 R) (locus A.ideal n \ interior (locus A.ideal n)))
    (a : AlongCenter A.ideal (locus A.ideal n \ interior (locus A.ideal n)) n) :
    BoundaryBound (A.up b a) n K k := by
  intro x hx u
  apply a.open_part b (fun _ hy hz => hz.2 hy)
  have t : x ∈ locus (A.up b a).ideal n :=
    locus_anti _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) u
  have v : x ∈ locus A.ideal n := a.locus_up g A.finite b t
  change x ∈ interior (locus A.ideal n)
  by_contra e
  apply e
  apply h x hx
  rw [Nat.mul_succ]
  exact a.id_add b ⟨v,e⟩ u

theorem solve (g : IsComplexManifold R)
    (s : ∀ W : Set R.space, AnalyticSubset R W → Dense Wᶜ → Stage (𝟙 R) W)
    (h : BoundaryBound A n K k) : ClearsBoundary A n K k := by
  induction k generalizing A with
  | zero => exact h.zero g
  | succ k ih =>
    have b := s _ (boundary_analytic g (analytic_locus g A.finite n))
      (dense_boundary_compl _)
    have a := (centre_iff g A.finite b.smooth).mpr sdiff_subset
    have d := ih (h.lower g b a)
    rw [Nat.add_comm]
    exact ClearsBoundary.step b a d

end BoundaryBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
