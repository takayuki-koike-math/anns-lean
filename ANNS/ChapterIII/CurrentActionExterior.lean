module

public import ANNS.ChapterIII.CurrentCarriedTest
public import ANNS.ChapterIII.TransposeDolbeault

/-! # ANNS III.2.146. Exterior differentiation transposed against compactly supported chart forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

theorem action_d {S : LocalCurrent Ω} (hs : S ∈ total Ω k) (η : Field (Test Ω) n) :
    action Ω (d (currentDirection Ω) S) η =
      (-1:ℂ)^(k+1) * action Ω S (onTests Ω .hol η + onTests Ω .anti η) := by
  induction hs using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,j,rfl,h⟩ := hv
    change action Ω (onCurrents Ω .hol v + onCurrents Ω .anti v) η = _
    rw [map_add,LinearMap.add_apply,action_derivative _ h,action_derivative _ h,map_add,mul_add]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,map_add,LinearMap.add_apply,hu,hv,map_add (action Ω) u v,
      LinearMap.add_apply,mul_add]
  | smul c u _ hu => rw [map_smul,map_smul,LinearMap.smul_apply,hu,map_smul,
      LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem action_exterior (T : Forms P k) (ha : Carried α K)
    (hk : IsCompact K) (hs : K ⊆ a.base) :
    localAction (differential P k T) a (read a α) =
      (-1:ℂ)^(k+1) * localAction T a (read a α.exterior) := by
  let η := retractTest a.domain (read a α)
  have h : includeForm a.domain (onTests a.domain .hol η + onTests a.domain .anti η) =
      read a α.exterior := by
    unfold η
    rw [map_add,includeForm_derivative,includeForm_derivative,carried_test a ha hk hs]
    rfl
  change action a.domain (d (currentDirection a.domain) (T.val a)) η =
    _ * action a.domain (T.val a) (retractTest a.domain (read a α.exterior))
  rw [action_d (T.property.2 a),← h,retract_eq]

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing