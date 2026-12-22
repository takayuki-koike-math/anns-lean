module

public import ANNS.ChapterIII.RemovingErrors
public import ANNS.ChapterIII.CommonMassCharge
public import ANNS.ChapterIII.IncreasingMetricSolution

/-! # ANNS III.2.113. Monotone smooth regularization with controlled curvature loss -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

/-- The precise regularization data used in the analytic proof. -/
structure Regularizes (s : P.SingularMetric) (ε : X → ℝ)
    (a : ℕ → P.Metric) (δ : ℕ → X → ℝ) : Prop where
  increases : IncreasesTo g a s
  loss : VanishingErrors g δ
  lower : ∀ i,SmoothCurvatureLower g (a i) (ε - δ i)

variable {s : P.SingularMetric} {ε : X → ℝ} {a : ℕ → P.Metric} {δ : ℕ → X → ℝ}
   (G : Fundamental.Metric b)

omit [T2Space X] in
theorem error_shift (hw : VanishingErrors g δ) (k q : ℕ) :
    VanishingErrors G (fun i ↦ degreeFactor q (δ (k+i))) := by
  obtain ⟨m,hm,hb⟩ := hw.bound
  refine ⟨fun i ↦ continuous_const.mul (hw.continuous (k+i)),
    fun i x ↦ mul_nonneg (Nat.cast_nonneg _) (hw.nonneg (k+i) x),
    ⟨degreeFactor q m,continuous_const.mul hm,fun i x ↦
    mul_le_mul_of_nonneg_left (hb (k+i) x) (Nat.cast_nonneg _)⟩,?_⟩
  filter_upwards [(volume_ac g G).ae_le hw.zero] with x hx
  have he := (tendsto_const_nhds (x := (q:ℝ))).mul (hx.comp (tendsto_add_atTop_nat k))
  rw [mul_zero] at he
  simpa only [Function.comp_def,degreeFactor,Nat.add_comm k] using he

variable {h k}

theorem change_lowerL2 (e : Lighter h k) (he : Dominates G g) (u : L2Forms g k n q) :
    lowerL2 G e n q (changeL2 g k G he q u) =
      changeL2 g h G he q (lowerL2 g e n q u) := by
  refine (embed_dense g k n q).induction ?_ ?_ u
  · rintro _ ⟨w,rfl⟩
    rw [changeL2_apply,lowerL2_apply,lowerL2_apply,changeL2_apply]
  exact isClosed_eq ((lowerL2 G e n q).continuous.comp (changeL2 g k G he q).continuous)
    ((changeL2 g h G he q).continuous.comp (lowerL2 g e n q).continuous)

theorem mass_bound (ha : IncreasesTo g a s) {i : ℕ} {u : L2Forms g (a 0) p q}
    {v : L2Forms g (a i) p q} (hv : lowerL2 g (ha.mono (Nat.zero_le i)) p q v = u) :
    ∀ᵐ x ∂dV g, ‖sectionOf g (a i) v x‖ ^ 2 ≤ singularMass g (a 0) s u x := by
  filter_upwards [ha.below g i,lowerL2_reverse_density g (ha.mono (Nat.zero_le i)) v] with x hx he
  rw [hv] at he
  rw [← he]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
