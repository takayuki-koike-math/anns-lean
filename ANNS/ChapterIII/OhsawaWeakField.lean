module

public import ANNS.ChapterIII.OhsawaDistributionSeries

/-! # ANNS III.2.196. Weak limits of fixed bidegree and transposition of d-bar. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def WeakField (w : ℕ → Bidegree.Field (Current Ω) n) (T : Bidegree.Field (Current Ω) n) : Prop :=
  ∀ η : Bidegree.Field (Test Ω) n, Tendsto (fun i => Bidegree.action Ω (w i) η)
    atTop (𝓝 (Bidegree.action Ω T η))

theorem WeakField.unique {w : ℕ → Bidegree.Field (Current Ω) n}
    {S T : Bidegree.Field (Current Ω) n} (s : WeakField w S) (t : WeakField w T) : S = T :=
  action_ext fun _ _ => tendsto_nhds_unique (s _) (t _)

theorem WeakField.derivative {w : ℕ → Bidegree.Field (Current Ω) n}
    {S : Bidegree.Field (Current Ω) n} (s : WeakField w S)
    (d : ∀ i, w i ∈ Bidegree.forms (Current Ω) n p q)
    (dt : S ∈ Bidegree.forms (Current Ω) n p q) :
    WeakField (fun i => onCurrents Ω .anti (w i)) (onCurrents Ω .anti S) := by
  intro η
  simp only [action_derivative .anti dt,action_derivative .anti (d _)]
  exact tendsto_const_nhds.mul (s (onTests Ω .anti η))

theorem weak_reconstruct (w : ℕ → Bidegree.Field (Current Ω) n)
    (d : ∀ i, w i ∈ Bidegree.forms (Current Ω) n p q)
    (a : Positivity.Index p n → Positivity.Index q n → Current Ω)
    (h : ∀ J K φ, Tendsto (fun i => readCoeff J K (w i) φ) atTop (𝓝 (a J K φ))) :
    WeakField w (writeCoeffs a) := by
  intro η
  have u (i : ℕ) : Bidegree.action Ω (w i) η =
      ∑ J : Positivity.Index p n, ∑ K : Positivity.Index q n,
        readCoeff J K (w i) (topTest (monomial J K) η) := by
    conv => lhs; rw [← formula_93 (d i)]
    simp only [map_sum,LinearMap.sum_apply,action_pure]
  simp only [u,writeCoeffs,map_sum,LinearMap.sum_apply,action_pure]
  exact tendsto_finsetSum _ (fun _ _ => tendsto_finsetSum _ (fun _ _ => h _ _ _))

end ANNS.ChapterIII.Ohsawa.ClosedRange

