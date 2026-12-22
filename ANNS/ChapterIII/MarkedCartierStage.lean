module

public import ANNS.ChapterIII.MarkedBoundaryBound

/-! # ANNS III.2.71–72. Blowing up a Cartier centre as an identity with a nontrivial controlled transform -/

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

theorem dense_boundary_compl (W : Set R.space) : Dense (W \ interior W)ᶜ := by
  intro x
  by_contra e
  have a : W \ interior W ∈ 𝓝 x := by
    refine mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds e) ?_
    exact fun y hy => Classical.byContradiction fun h => hy (subset_closure h)
  exact (mem_of_mem_nhds a).2
    (mem_interior_iff_mem_nhds.mpr (mem_of_superset a sdiff_subset))

theorem cartier_stage (g : IsComplexManifold R) (w : Smooth R Z) (v : Dense Zᶜ)
    (u : Modules.Invertible (vanishing R Z).asModule) : Stage (𝟙 R) Z := by
  have h := example_2_31_i g
  exact .universal ((Steps.identity h (manifold_reduced g) Z).over w.1 v) w (blowup_id h u)

theorem AlongCenter.id_total (b : Stage (𝟙 R) Z) (a : AlongCenter A.ideal Z n) (x : R.space) :
    A.atPoint x = (vanishing R Z).atPoint x ^ n * (A.up b a).atPoint x := by
  have r := FiniteIdeal.total b a x
  rwa [A.pull_id,exceptional,extend_id] at r

theorem AlongCenter.id_add (b : Stage (𝟙 R) Z) (a : AlongCenter A.ideal Z n)
    (hx : x ∈ Z) (v : x ∈ locus (A.up b a).ideal d) : x ∈ locus A.ideal (d+n) := by
  change A.atPoint x ≤ _ ^ (d+n)
  have h : x ∈ (vanishing R Z).support := (support_vanishing b.smooth.1).ge hx
  rw [a.id_total b,Nat.add_comm,pow_add]
  exact mul_le_mul' (Ideal.pow_right_mono
    (le_maximalIdeal ((vanishing R Z).mem_support.mp h)) _) v

theorem AlongCenter.open_part (a : AlongCenter A.ideal Z n) (b : Stage π Z)
    (v : ∀ x ∈ interior (locus A.ideal n), x ∉ Z) :
    π.val.base ⁻¹' interior (locus A.ideal n) ⊆ interior (locus (A.up b a).ideal n) := by
  apply interior_maximal _ (isOpen_interior.preimage π.val.base.hom.continuous)
  intro y hy
  exact a.away b (show y ∈ π.val.base ⁻¹' (locus A.ideal n \ Z) from
    ⟨interior_subset hy,v _ hy⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
