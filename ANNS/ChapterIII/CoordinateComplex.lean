module

public import ANNS.ChapterIII.CoordinateHomotopy
public import ANNS.ChapterIII.AntiholomorphicDegree
public import ANNS.ChapterIII.CauchyTransposition
public import ANNS.ChapterIII.CauchySmoothMap

/-! # ANNS III.2.114. Common restriction and primitive operations for smooth functions and distributions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open TensorProduct FiberHodge
variable {E : Opens (H n) → Type} [∀ Ω,AddCommGroup (E Ω)] [∀ Ω,Module ℂ (E Ω)]

structure CoordinateComplex (E : Opens (H n) → Type)
    [∀ Ω,AddCommGroup (E Ω)] [∀ Ω,Module ℂ (E Ω)] where
  D : ∀ Ω,Fin n → Module.End ℂ (E Ω)
  res : ∀ {V Ω : Opens (H n)},V ≤ Ω → E Ω →ₗ[ℂ] E V
  id : ∀ Ω,res (le_refl Ω) = LinearMap.id
  trans : ∀ {W V Ω} (h₁ : W ≤ V) (h₂ : V ≤ Ω) a,res h₁ (res h₂ a) = res (h₁.trans h₂) a
  natural : ∀ {V Ω} (h : V ≤ Ω) i a,res h (D Ω i a) = D V i (res h a)
  square : ∀ Ω u,derive .anti (D Ω) (derive .anti (D Ω) u) = 0
  lift : ∀ {Ω V},Window Ω V → Fin n → E Ω →ₗ[ℂ] E V
  eliminate : ∀ {Ω V} (c : Window Ω V) i,Eliminates (D Ω) (D V) (res c.le) (lift c i) i

def smoothComplex (n : ℕ) : CoordinateComplex (Scalar (n := n)) where
  D Ω := partialOp (direction Ω) .anti
  res h := regionMap h
  id Ω := LinearMap.ext fun f ↦ scalar_ext fun _ hz ↦ (regionMap_eq _ _ hz).self_of_nhds
  trans h₁ h₂ f := scalar_ext fun _ hz ↦ by
    rw [(regionMap_eq h₁ _ hz).self_of_nhds,(regionMap_eq h₂ f (h₁ hz)).self_of_nhds,
      (regionMap_eq (h₁.trans h₂) f hz).self_of_nhds]
  natural h := regionMap_partial h
  square Ω := (mini_exercise_1_10 Ω .anti).1
  lift c := c.onSmooth
  eliminate c i := ⟨c.smooth_cancel i,fun _ hij ↦ c.smooth_commute hij⟩

open Plurisubharmonic.PotentialCurrent in
def distributionComplex (n : ℕ) : CoordinateComplex (fun Ω : Opens (H n) ↦ Current Ω) where
  D Ω := partialOp (currentDirection Ω) .anti
  res h := restrictScalar h
  id Ω := by
    ext T ψ
    change T (TestFunction.monoCLM ℂ ψ) = T ψ
    exact congrArg T (TestFunction.ext fun z ↦ congrFun (extend_eq le_rfl ψ) z)
  trans h₁ h₂ T := by
    apply ContinuousLinearMap.ext
    intro ψ
    change T (TestFunction.monoCLM ℂ (TestFunction.monoCLM ℂ ψ : Test _)) = T (TestFunction.monoCLM ℂ ψ)
    apply congrArg T
    apply TestFunction.ext
    intro z
    rw [extend_eq h₂,extend_eq h₁,extend_eq (h₁.trans h₂)]
  natural h := restrict_partial h .anti
  square Ω := (mini_exercise_1_10 Ω .anti).2.2
  lift c := c.onCurrent
  eliminate c i := ⟨c.current_cancel i,fun _ hij ↦ c.current_commute hij⟩

end ANNS.ChapterIII.LocalDolbeault
