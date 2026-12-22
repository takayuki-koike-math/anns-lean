module

public import ANNS.ChapterIII.MaximalGraphFacts

/-! # ANNS III.2.107. Passing a quadratic test estimate to the kernel of the next operator -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace ANNS.ChapterIII.L2Existence

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {T : Operator.Map E F} {D : Operator.Map F G} {g : F} {C c : ℝ}


open GraphCore
variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]

/-- A joint core for consecutive test pairs, phrased entirely in terms of
their weak equations. No adjoint domain or range conclusion is assumed. -/
def Joint (P : Pair V W E F) (D : Pair W Z F G) : Prop :=
  ∀ u v w, D.Weak u v → P.dual.Weak u w →
    ∃ a : ℕ → W, Tendsto (fun i ↦ P.k (a i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ D.k (D.a (a i))) atTop (𝓝 v) ∧
      Tendsto (fun i ↦ P.j (P.b (a i))) atTop (𝓝 w)

variable (P : Pair V W E F) (D : Pair W Z F G)

theorem joint_from_defect (hj : DenseRange P.j) (hl : DenseRange D.k) (he : P.k = D.j)
    (h : NoDefect D.j (D.laplace P.dual)) : Joint P D := by
  intro u v w hv hw
  obtain ⟨a,ha,hb,hc⟩ := D.joint_density P.dual he hl hj h hv hw
  rw [← he] at ha
  exact ⟨a,ha,hb,hc⟩

omit [CompleteSpace F] [CompleteSpace G] in
theorem pass_to_kernel (hj : DenseRange P.j) (hk : DenseRange P.k) (hl : DenseRange D.k)
    (hd : Joint P D) (L : F → ℝ) (hL : Continuous L) (C : ℝ)
    (h : ∀ a, L (P.k a) ≤ C * (‖D.k (D.a a)‖ ^ 2 + ‖P.j (P.b a)‖ ^ 2))
    (u : P.maximal.adjoint.domain) (hu : u.val ∈ D.maximal.ker) :
    L u.val ≤ C * ‖P.maximal.adjoint u‖ ^ 2 := by
  obtain ⟨a,ha,hb,hc⟩ := hd _ _ _ ((D.maximal_graph hl _ _).mp (graph_zero.mpr hu))
    (adjoint_weak P hj hk u)
  have hx := le_of_tendsto_of_tendsto ((hL.tendsto _).comp ha)
    ((tendsto_const_nhds (x := C)).mul ((hb.norm.pow 2).add (hc.norm.pow 2)))
    (Eventually.of_forall fun i ↦ h (a i))
  simpa using hx

end ANNS.ChapterIII.L2Existence
