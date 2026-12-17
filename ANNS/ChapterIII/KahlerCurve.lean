module

public import ANNS.ChapterIII.KahlerCondition

/-! # ANNS III.2.6. Every Hermitian metric on a complex curve is Kähler -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

theorem Metric.kahler_of_dim_le_one (a : Metric h) (hn : n ≤ 1) : a.Kahler := by
  intro p
  rw [← show a.ClosedAt p = a.form.ClosedAt p from rfl,a.at_point_iff]
  apply ContinuousAlternatingMap.ext
  intro v
  refine AlternatingMap.map_linearDependent
    (extDeriv (NormalCoordinates.form (h.matrixIn a.val (h.coord p))) (h.coord p p)).toAlternatingMap
    v ?_
  intro hi
  have hd := hi.fintype_card_le_finrank
  have hei := A.real_dim p
  rw [h p] at hei
  rw [Fintype.card_fin,hei] at hd
  omega

theorem Metric.kahler_curve {k : A.Pure 1} (a : Metric k) : a.Kahler :=
  a.kahler_of_dim_le_one le_rfl

theorem PositiveForm.kahler_curve {k : A.Pure 1} (w : PositiveForm k) : w.Kahler :=
  w.kahler_iff.mpr w.metric.kahler_curve

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
