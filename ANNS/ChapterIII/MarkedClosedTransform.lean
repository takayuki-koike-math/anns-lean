module

public import ANNS.ChapterIII.MarkedCoefficientStep
public import ANNS.ChapterIII.StrictSubspaceExistence

/-! # ANNS III.2.71–72. Compatibility of controlled transforms with a closed subspace containing the centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1710000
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
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}

theorem exceptional_on_closed (c : ClosedEmbedding.Presentation i) (z : Z ⊆ range i.val.base)
    (v : i.val.base ⁻¹' Z = W) (e : q ≫ i = j ≫ π) :
    extendIdeal j (exceptional π Z) = exceptional q W := by
  rw [exceptional,← extend_comp,← e,extend_comp,closed_center c z,v,exceptional]

theorem FiniteIdeal.up_closed (c : ClosedEmbedding.Presentation i) (z : Z ⊆ range i.val.base)
    (v : i.val.base ⁻¹' Z = W) (e : q ≫ i = j ≫ π) (b : Stage π Z) (t : Stage q W)
    (a : AlongCenter A.ideal Z n) (u : AlongCenter (A.pull i).ideal W n) :
    (A.up b a).pull j = (A.pull i).up t u := by
  symm
  apply up_eq
  have he := (a.factors A.finite b).pull j
  rw [← extend_comp,← e,extend_comp,exceptional_on_closed c z v e] at he
  exact he

theorem AlongCenter.closed (a : AlongCenter A.ideal Z n) (c : ClosedEmbedding.Presentation i)
    (z : Z ⊆ range i.val.base) (v : i.val.base ⁻¹' Z = W) :
    AlongCenter (A.pull i).ideal W n := by
  have e := Divisible.pull a i
  rw [closed_center c z,v] at e
  exact e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
