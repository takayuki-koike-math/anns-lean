module

public import ANNS.ChapterIII.RegularLevel

/-! # ANNS III.2.52. The local inverse of projection to the free coordinates -/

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

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

open Slice Atlas

namespace Level

variable {f : H n → H r} (a : Level p f d)

def free : H n → H d := first d r ∘ a.e
def param : H d → H n := a.e.symm ∘ incl d r

theorem at_center : incl d r (a.free p.val) = a.e p.val := by
  change incl d r (first d r (a.e p.val)) = _
  rw [a.zero,map_zero,map_zero]

theorem sheet : Parametrization.LocalSheet a.free (Euclidean.ambient (zeros D f)) p.val := by
  have ht : incl d r (a.free p.val) ∈ a.e.target := by
    rw [a.at_center]
    exact a.e.map_source a.mem
  refine ⟨((first d r).analyticAt _).comp (a.hol _ a.mem),a.param,
    (a.inv _ ht).comp ((incl d r).analyticAt _),?_,?_,?_⟩
  · change a.e.symm (incl d r (a.free p.val)) = _
    rw [a.at_center,a.e.left_inv a.mem]
  · filter_upwards [(incl d r).continuous.continuousAt.eventually
      (a.e.open_target.eventually_mem ht)] with y hy
    have h1 : a.param y ∈ a.e.source := a.e.map_target hy
    have h2 : a.e (a.param y) = incl d r y := a.e.right_inv hy
    rw [a.ambient_iff h1]
    change last d r _ = 0 ∧ first d r (a.e (a.param y)) = y
    rw [h2,last_incl,first_incl]
    exact ⟨rfl,rfl⟩
  filter_upwards [a.e.open_source.eventually_mem a.mem] with z hz h
  change a.e.symm (incl d r (first d r (a.e z))) = z
  rw [incl_first ((a.ambient_iff hz).mp h),a.e.left_inv hz]

include a in
theorem smooth : SmoothLocus.At (model D) (zeros D f) p d :=
  Euclidean.regular_sheet a.sheet

end Level

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
