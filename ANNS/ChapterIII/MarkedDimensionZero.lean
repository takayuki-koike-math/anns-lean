module

public import ANNS.ChapterIII.MarkedClearBoundary

/-! # ANNS III.2.71–72. End of dimension descent when the contact hypersurface has dimension zero -/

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

theorem zero_interior (v : ModeledAt R x 0) (hx : x ∈ W) : x ∈ interior W := by
  obtain ⟨a,ha⟩ := v.patch
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (a.immersion.base_open.isOpen_range.mem_nhds
    (show x ∈ range a.i.val.base from ⟨a.center,a.atCenter⟩)) ?_
  rintro _ ⟨p,rfl⟩
  have t : p = a.center := by
    apply Subtype.ext
    funext i
    have : i.val < a.dim := i.isLt
    omega
  change a.i.val.base p ∈ W
  rwa [t,a.atCenter]

theorem zero_boundary (h : IsComplexManifold R) (v : ∀ x ∈ K, ModeledAt R x 0)
    (A : FiniteIdeal R) (n : ℕ) : ClearsBoundary A n K 0 := by
  apply ClearsBoundary.start h
  exact fun x hx t => hx.2 (zero_interior (v x t) hx.1)

theorem CoefficientTransform.dimension_one (c : CoefficientTransform A n M C)
    (v : ∀ x ∈ K, ModeledAt R x 1) : Clears A (n+1) K 1 := by
  apply c.clear_more (k := 0)
  apply zero_boundary c.space
  intro y hy
  exact c.equation.dim c.manifold y (v _ hy)

theorem Contact.dimension_one (w : Contact h A n M) (v : ∀ x ∈ K, ModeledAt R x 1) :
    Clears A (n+1) K 1 :=
  (CoefficientTransform.start w).dimension_one v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
