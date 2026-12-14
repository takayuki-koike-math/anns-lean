module

public import ANNS.ChapterI.GraphCoreJoint

/-! # I.8.63. The five conclusions for graded Hilbert tests with trivial defect. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.GraphCore

open Filter Topology WithLp
open scoped InnerProductSpace ComplexConjugate
variable {V W H K : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
namespace Pair
variable {U L : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (P : Pair V W H K) (Q : Pair V U H L) (hj : Q.j=P.j)

variable [CompleteSpace H] [CompleteSpace K]

/-- Apply once for d and once for the codifferential. -/
theorem single_density (hp : DenseRange P.k) (sq : ∀ y,P.a (Q.b y)=0)
    (h : NoDefect P.j (P.laplace Q)) {u : H} {v : K} (hv : P.Weak u v) :
    ∃ f : ℕ → V,Tendsto (fun i ↦ P.j (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ P.k (P.a (f i))) atTop (𝓝 v) :=
  P.approximate (P.weak_mem hp (fun x ↦ Q.b (Q.a x)) (fun x ↦ sq (Q.a x)) h hv)

theorem single_adjoint (h₀ : DenseRange P.j) (hp : DenseRange P.k) (sq : ∀ y,P.a (Q.b y)=0)
    (h : NoDefect P.j (P.laplace Q)) : P.maximal.adjoint=P.dual.maximal :=
  P.maximal_adjoint h₀ hp (fun x ↦ Q.b (Q.a x)) (fun x ↦ sq (Q.a x)) h

variable [CompleteSpace L]
include hj

theorem joint_density (hp : DenseRange P.k) (hq : DenseRange Q.k)
    (h : NoDefect P.j (P.laplace Q)) {u : H} {v : K} {w : L}
    (hv : P.Weak u v) (hw : Q.Weak u w) :
    ∃ f : ℕ → V,Tendsto (fun i ↦ P.j (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ P.k (P.a (f i))) atTop (𝓝 v) ∧
      Tendsto (fun i ↦ Q.k (Q.a (f i))) atTop (𝓝 w) := by
  let A := P.joint Q hj
  have he : A.Weak u (toLp 2 (v,w)) := (P.joint_weak Q hj).mpr ⟨hv,hw⟩
  have hs : NoDefect A.j (fun x ↦ A.b (A.a x)+0) := by
    simp only [add_zero]
    exact h
  obtain ⟨f,hf,hd⟩ := A.approximate
    (A.weak_mem (P.joint_dense Q hj hp hq) (fun _ ↦ 0) (fun _ ↦ map_zero _) hs he)
  have ht := ((prodContinuousLinearEquiv 2 ℂ K L).continuous.tendsto _).comp hd
  change Tendsto (fun i ↦ (P.k (P.a (f i)),Q.k (Q.a (f i)))) atTop (𝓝 (v,w)) at ht
  exact ⟨f,hf,ht.fst_nhds,ht.snd_nhds⟩

theorem joint_energy (h : NoDefect P.j (P.laplace Q)) {u v : H}
    (hw : ∀ x,⟪P.j (P.laplace Q x),u⟫_ℂ=⟪P.j x,v⟫_ℂ) :
    ∃ a : K,∃ b : L,P.Weak u a ∧ Q.Weak u b ∧ ⟪u,v⟫_ℂ=(‖a‖:ℂ)^2+(‖b‖:ℂ)^2 := by
  obtain ⟨a,ha,hE⟩ := (P.joint Q hj).energy h (u:=u) (v:=v) hw
  obtain ⟨hp,hq⟩ := (P.joint_weak Q hj).mp ha
  refine ⟨_,_,hp,hq,hE.trans ?_⟩
  exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 a

end Pair

end ANNS.GraphCore
