module

public import ANNS.ChapterIII.AxisStrictTrace
public import ANNS.ChapterIII.TranslatedPanel
public import ANNS.ChapterIII.TriangularChart

/-! # ANNS III.2.73. Covering the exceptional locus and testing smoothness of strict transforms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

open Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Along
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable (a : Panel M) [T2Space X] [SecondCountableTopology X]

open Crossings

omit [SecondCountableTopology X] in
theorem charts {q : a.center.space} (h : a.center.proj q ∈ a.e.source) :
    (∃ z : H 2, a.first.loc z = q) ∨ ∃ z : H 2, a.second.loc z = q := by
  rw [← Set.mem_range,← Set.mem_range,a.first.range_loc,a.second.range_loc]
  exact a.cover h

theorem fiber {q : a.center.space} (h : q ∈ a.exc.val) :
    (∃ z : H 2, a.first.loc z = q) ∨ ∃ z : H 2, a.second.loc z = q :=
  a.charts (by rw [show a.center.proj q = a.origin from h];exact a.mem _)

omit [SecondCountableTopology X] in
theorem recover {z : H 2} (hz : z 0 ≠ 0) : ∃ w : H 2, a.first.loc w = a.second.loc z := by
  refine ⟨![z 0 * z 1,(z 0)⁻¹],(a.overlap _ _ (inv_ne_zero hz)).trans (congrArg a.second.loc ?_)⟩
  apply pair_ext
  · exact inv_inv _
  change z 0 * z 1 * (z 0)⁻¹ = _
  field_simp

theorem smooth_lift {P : Weil.Component M.object}
    (h : ∀ p ∈ P.val, SmoothLocus.At M.object P.val p 1)
    (he : ∀ q ∈ (a.lift P).val, q ∈ a.exc.val →
      SmoothLocus.At a.up.object (a.lift P).val q 1) :
    ∀ q ∈ (a.lift P).val, SmoothLocus.At a.up.object (a.lift P).val q 1 := by
  intro q hq
  by_cases hx : q ∈ a.exc.val
  · exact he q hq hx
  have hc := analytic_closed P.property.1
  exact (smooth_off a.modification (y := q) hx hc).mpr
    (h _ (strict_subset a.down _ hc hq))

theorem exc_normal {q : a.center.space} (hq : q ∈ a.exc.val) :
    NormalAt a.up.object a.exc.val q := of_frame (a.center.adapted ⟨q,hq⟩)

omit [T2Space X] [SecondCountableTopology X] in
theorem graph_regular {G : Set M.object.space} {k : ℕ}
    (he : ∀ z, a.loc z ∈ G ↔ z 1 ^ k = z 0) {z : H 2} (hz : a.loc z ∈ G) :
    SmoothLocus.At M.object G (a.loc z) 1 ∧ NormalAt M.object G (a.loc z) := by
  have h (w : H 2) : (a.shear k).loc w ∈ G ↔ w 0 = 0 := by
    change a.loc (reflect k w) ∈ G ↔ _
    rw [he]
    change w 1 ^ k = w 1 ^ k - w 0 ↔ _
    rw [eq_comm,sub_eq_self]
  have e : (a.shear k).loc (reflect k z) = a.loc z := congrArg a.loc (involutive k z)
  rw [← e] at hz ⊢
  exact ⟨(a.shear k).smooth_axis 0 h _ hz,(a.shear k).normal_axis 0 h _ hz⟩

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
