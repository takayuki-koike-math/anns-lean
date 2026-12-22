module

public import ANNS.ChapterIII.NaturalCoordinates

/-! # ANNS III.2.71–72. Smoothness of entire graphs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

def foot (z : H 3) : H 2 := pair (z 0) (z 1)

def graph (F : H 2 → ℂ) (p : H 2) : H 3 := triple (p 0) (p 1) (F p)

def sheet (F : H 2 → ℂ) : Set (H 3) := {z | z 2 = F (foot z)}

theorem foot_analytic (z : H 3) : AnalyticAt ℂ foot z :=
  pair_analytic (projection 0 z) (projection 1 z)

theorem graph_analytic (v : AnalyticAt ℂ F p) : AnalyticAt ℂ (graph F) p :=
  triple_analytic (projection 0 p) (projection 1 p) v

theorem retract (F : H 2 → ℂ) (p : H 2) : foot (graph F p) = p :=
  pair_eta p

theorem graph_mem (F : H 2 → ℂ) (p : H 2) : graph F p ∈ sheet F := by
  change F p = F (foot (graph F p))
  rw [retract]

theorem graph_eq (e : z ∈ sheet F) : graph F (foot z) = z := by
  change z 2 = F (foot z) at e
  change triple (z 0) (z 1) (F (foot z)) = z
  rw [← e,triple_eta]

theorem sheet_analytic (v : ∀ x, AnalyticAt ℂ F x) : AnalyticSubset (affine 3) (sheet F) := by
  apply analytic_all.mpr
  intro (x : H 3)
  apply of_good_single (L := Atlas.plain 3) (g := fun z => z 2 - F (foot z))
  · exact plain_iff.mpr ((projection 2 x).sub ((v _).comp (x := (show H 3 from x)) (foot_analytic x)))
  exact Eventually.of_forall fun _ => sub_eq_zero.symm

theorem sheet_smooth (v : ∀ x, AnalyticAt ℂ F x) : Smooth (affine 3) (sheet F) :=
  smooth_graph (complex 3) (sheet_analytic v) (Atlas.plain 2).manifold
    (arrow (fun x => graph_analytic (v x))) (arrow foot_analytic)
    (graph_mem F) (retract F) (fun _ h => graph_eq h)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
