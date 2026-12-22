module

public import ANNS.ChapterIII.AxisLelongPoincare
public import ANNS.ChapterIII.AxisDivisor
public import ANNS.ChapterIII.CrossingAxes

/-! # ANNS III.2.101. On the ringed plane the two currents in (173) are obtained from smooth single prime divisors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

open PlaneCusp (axisFunction axisPrime)
open ANNS.ChapterII.Ringed Reduction

theorem surface : Node.A.manifold.chart.atlas.Pure 2 :=
  (pure_iff _).mp ((Atlas.pure_iff _).mpr (Atlas.plain_pure 2))

theorem regular (i : Fin 2) :
    Lelong.Regular (R := Node.A.object) (axisFunction i) := by
  intro x
  refine ⟨(1 : H 2),?_,?_⟩
  · change (1 : H 2) ∈ connectedComponent (x : H 2)
    exact isPreconnected_univ.subset_connectedComponent (mem_univ _) (mem_univ _)
  · change Node.A.object.value (U := ⊤) ⟨(1:H 2),trivial⟩ (Node.coord i) ≠ 0
    rw [Atlas.value]
    exact one_ne_zero

theorem divisor (i : Fin 2) :
    Lelong.div Node.A.manifold (axisFunction i) (regular i) = Principal.single (axisPrime i) := by
  rw [Lelong.div]
  exact Principal.zeroDivisor_single _ _ _ (PlaneCusp.axis_locus _) (PlaneCusp.axis_prime _)

theorem smooth_axis (i : Fin 2) :
    IsComplexManifold (subspace Node.A.object (Node.axis i)) := by
  rw [subspace,atlas_vanishing]
  let _ : T2Space Node.A.object.space := Node.A.manifold.hausdorff
  let _ : SecondCountableTopology Node.A.object.space := Node.A.manifold.countable
  exact ⟨inferInstanceAs (T2Space (Node.B i).base),
    inferInstanceAs (SecondCountableTopology (Node.B i).base),fun z ↦ ⟨1,Node.axis_pure i z⟩⟩

theorem global_formula (i : Fin 2) (C : Source.Centers Node.A.manifold surface)
    (K : CompactExhaustion Node.A.object.space) :
    ∃! T,Lelong.Formula Node.A.manifold surface C K (axisFunction i) (regular i) T := by
  apply Lelong.of_smooth
  intro P hp
  rw [divisor,Principal.single_apply] at hp
  have he : P = axisPrime i := by
    by_contra hn
    exact hp (ite_eq_right hn)
  rw [he]
  exact smooth_axis _

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
