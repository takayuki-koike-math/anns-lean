module

public import ANNS.ChapterIII.MarkedDimensionZero

/-! # ANNS III.2.71–72. A uniform bound away from whole components on compact sets -/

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

open Fractions

theorem interior_of_bot (a : I.FiniteAt x) (h : I.atPoint x = ⊥) (n : ℕ) :
    x ∈ interior (locus I n) := by
  have w := generates_near a (f := (0 : Sections R.space ⊤)) trivial (by
    rw [h,map_zero,eq_comm,Ideal.span_singleton_eq_bot])
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [w] with y hy
  have g := hy trivial
  rw [map_zero,Ideal.span_singleton_eq_bot.mpr rfl] at g
  exact (show I.atPoint y ≤ _ from g.le.trans bot_le)

theorem interior_iff_bot (g : IsComplexManifold R) (hn : 0 < n) :
    x ∈ interior (locus A.ideal n) ↔ A.atPoint x = ⊥ := by
  refine ⟨fun hx => ?_,fun h => interior_of_bot (A.ideal.finite_iff.mp A.finite x) h n⟩
  exact stalk_zero_of_interior (example_2_31_i g) (manifold_reduced g)
    (interior_mono ((locus_anti A.ideal hn).trans (locus_one _).le) hx)

/-- Over K, each order is below n(k+1), except on whole components. -/
def BoundaryBound (A : FiniteIdeal R) (n : ℕ) (K : Set R.space) (k : ℕ) : Prop :=
  ∀ x ∈ K, x ∈ locus A.ideal (n*(k+1)) → x ∈ interior (locus A.ideal n)

theorem boundary_bound (g : IsComplexManifold R) (hc : IsCompact K) (A : FiniteIdeal R)
    (hn : 0 < n) : ∃ k, BoundaryBound A n K k := by
  have t := hc.inter_right (isOpen_interior (s := locus A.ideal n)).isClosed_compl
  obtain ⟨k,hk⟩ := bounded_near g A.finite t (fun x hx b =>
    hx.2 (interior_of_bot (A.ideal.finite_iff.mp A.finite x) b n))
  refine ⟨k,fun x hx v => Classical.byContradiction fun e => hk ⟨hx,e⟩ ?_⟩
  exact locus_anti A.ideal (Nat.le_mul_of_pos_left _ hn) v

theorem BoundaryBound.zero (g : IsComplexManifold R) (a : BoundaryBound A n K 0) :
    ClearsBoundary A n K 0 := by
  apply ClearsBoundary.start g
  intro x hx hx'
  exact hx.2 (a x hx' (by rw [Nat.mul_one]; exact hx.1))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
