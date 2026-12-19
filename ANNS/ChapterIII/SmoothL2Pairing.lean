module

public import ANNS.ChapterIII.PointHermitianProduct

/-! # ANNS III.2.105. The integral pairing for smooth bundle-valued forms and the integrability of tests -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

variable {u v w : P.MixedForm ⊤}

theorem point_sub (u v w : P.MixedForm ⊤) (y : X) :
    point g h (u-v) w y = point g h u w y - point g h v w y := by
  rw [eq_sub_iff_add_eq,← point_add,sub_add_cancel]

theorem point_neg (u v : P.MixedForm ⊤) (y : X) :
    point g h (-u) v y = -point g h u v y := by
  rw [← neg_one_smul ℂ u,point_smul,neg_one_mul]

theorem point_add' (u v w : P.MixedForm ⊤) (y : X) :
    point g h u (v+w) y = point g h u v y + point g h u w y := by
  rw [point_symm,point_add,map_add,← point_symm,← point_symm]

theorem point_smul' (u v : P.MixedForm ⊤) (c : ℂ) (y : X) :
    point g h u (c • v) y = conj c * point g h u v y := by
  rw [point_symm,point_smul,map_mul,← point_symm]

theorem point_zero (v : P.MixedForm ⊤) (y : X) : point g h 0 v y = 0 := by
  simpa using point_smul g h 0 v 0 y

theorem point_zero' (v : P.MixedForm ⊤) (y : X) : point g h v 0 y = 0 := by
  rw [point_symm,point_zero,map_zero]

theorem point_integrable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    (he : Compact u ∨ Compact v) : Integrable (point g h u v) (dV g) := by
  rcases he with ⟨K,hk,hu⟩|⟨K,hk,hv⟩
  · exact Carried.integrable g
      (Supported.pair h (Or.inl (Supported.symbol g hu Natural.star))) hk
  · exact Carried.integrable g (Supported.pair h (Or.inr hv)) hk

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

/-- Integrated smooth pairing. The adjoint identities below always ensure integrability. -/
def l2 (g : Fundamental.Metric b) (h : P.Metric) (u v : P.MixedForm ⊤) : ℂ :=
  ∫ y,point g h u v y ∂dV g

theorem l2_symm (u v : P.MixedForm ⊤) : l2 g h u v = conj (l2 g h v u) := by
  rw [l2,l2,← integral_conj]
  exact integral_congr_ae (ae_of_all _ (point_symm g h u v))

theorem l2_sub [T2Space X] (u v : P.MixedForm ⊤) (hw : Compact w) :
    l2 g h (u-v) w = l2 g h u w - l2 g h v w := by
  simp only [l2,point_sub]
  exact integral_sub (point_integrable g h (Or.inr hw)) (point_integrable g h (Or.inr hw))

theorem l2_add [T2Space X] (u v : P.MixedForm ⊤) (hw : Compact w) :
    l2 g h (u+v) w = l2 g h u w + l2 g h v w := by
  simp only [l2,point_add]
  exact integral_add (point_integrable g h (Or.inr hw)) (point_integrable g h (Or.inr hw))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
