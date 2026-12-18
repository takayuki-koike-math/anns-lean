module

public import ANNS.ChapterIII.JointZeros

/-! # ANNS III.2.37. Preservation of local equations and values after pulling back to a chart -/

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

variable (a : T ⟶ R) (ha : ∀ y, a.val.base y ∈ U)

theorem pull_value (s : Sections R.space U) (p : T.space) :
    atPointValue T p (ClosedChart.pull a ha s) =
    R.value (U := U) ⟨a.val.base p,ha p⟩ s := by
  refine (congrArg (T.germValue p) (ClosedChart.germ_pull a ha s p)).trans ?_
  refine (congrArg (T.germValue p)
    (AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply a.val.toHom U p (ha p) s)).trans ?_
  exact LocRingSpC.remark_3_95 a (V := U) ⟨p,ha p⟩ s

theorem pull_zeroSet (s : Fin m → Sections R.space U) :
    ZeroSet (R := T) (fun i ↦ ClosedChart.pull a ha (s i)) =
      a.val.base ⁻¹' ZeroSet (R := R) s := by
  ext p
  rw [in_zeros,Set.mem_preimage,zeros_iff _ (ha p)]
  exact forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0) (pull_value a ha (s i) p))

theorem pull_vanishing (s : Fin m → Sections R.space U) (t : Sections R.space U)
    (p : T.space)
    (h : germAt R (ha p) t ∈ (vanishing R (ZeroSet (R := R) s)).atPoint (a.val.base p)) :
    ∀ᶠ y in 𝓝 p, y ∈ ZeroSet (R := T) (fun i ↦ ClosedChart.pull a ha (s i)) →
      atPointValue T y (ClosedChart.pull a ha t) = 0 := by
  have ht := (vanishing_germ (ha p) _).mp h
  rw [pull_zeroSet]
  filter_upwards [a.val.base.hom.continuous.continuousAt.eventually ht] with y hy h0
  exact (pull_value a ha t y).trans (hy (ha y) h0)

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
