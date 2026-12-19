module

public import ANNS.ChapterIII.IntegrablePotential

/-! # ANNS III.2.100. The potential defines an actual d-closed real semi-positive current in bidegree (1,1) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

theorem closed_iddbar (T : Field (Current Ω) n) :
    d (currentDirection Ω) (Complex.I •
      onCurrents Ω .hol (onCurrents Ω .anti T)) = 0 := by
  have hd := double_complex (current_comm Ω) (onCurrents Ω .anti T)
  have he := hd.2.2
  rw [(double_complex (current_comm Ω) T).2.1,map_zero,zero_add] at he
  rw [map_smul,d,LinearMap.add_apply,hd.1,he,zero_add,smul_zero]

structure ClosedPositive (S : CoeffCurrent Ω) : Prop where
  type : S ∈ forms (Current Ω) n 1 1
  closed : d (currentDirection Ω) S = 0
  positive : NonnegativeTests (n-1) S
  real : barField (barCurrent Ω) S = S

theorem current_type (Ω : Opens (H n)) (u : H n → WithBot ℝ) :
    current Ω u ∈ forms (Current Ω) n 1 1 := by
  rw [current,hessian_eq]
  exact matrixCurrent_type _ _

theorem current_closed (Ω : Opens (H n)) (u : H n → WithBot ℝ) :
    d (currentDirection Ω) (current Ω u) = 0 := closed_iddbar _

theorem Potential.positive (hu : Potential Ω u) : ClosedPositive (current Ω u) := by
  have ht := current_type Ω u
  suffices h : NonnegativeTests (n-1) (current Ω u) ∧
      barField (barCurrent Ω) (current Ω u) = current Ω u from
    ⟨ht,current_closed _ _,h.1,h.2⟩
  by_cases hn : 1 ≤ n
  · have hp : NonnegativeTests (n-1) (current Ω u) := by
      rw [current,hessian_eq,nonnegative_iff (Positivity.split hn)]
      exact hu.repr.current hn hu.integrable
    exact ⟨hp,oneline_real hn ht hp⟩
  have hn' : n = 0 := by omega
  subst n
  have he : current Ω u = 0 := by simp [current,hessian_eq,matrixCurrent]
  rw [he,map_zero]
  refine ⟨fun A hA ↦ ?_,rfl⟩
  rw [map_zero]
  exact zero_positive Ω

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
