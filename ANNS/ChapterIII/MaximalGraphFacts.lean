module

public import ANNS.ChapterIII.LeastNormSolution
public import ANNS.ChapterI.GraphCoreTheorem

/-! # ANNS III.2.107. Basic properties of the maximal test realization -/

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

variable (P : Pair V W E F)

omit [CompleteSpace E] [CompleteSpace F] in
theorem maximal_closed (hk : DenseRange P.k) : P.maximal.IsClosed := by
  have e : (P.maximal.graph : Set (E × F)) =
      ⋂ y : W, {z | ⟪P.k y,z.2⟫_ℂ = ⟪P.j (P.b y),z.1⟫_ℂ} := by
    ext ⟨u,v⟩
    rw [SetLike.mem_coe,P.maximal_graph hk,mem_iInter]
    rfl
  change IsClosed (P.maximal.graph : Set (E × F))
  rw [e]
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_const.inner continuous_snd)
    (continuous_const.inner continuous_fst)

omit [CompleteSpace E] [CompleteSpace F] in
theorem maximal_test (hk : DenseRange P.k) (x : V) :
    (P.j x,P.k (P.a x)) ∈ P.maximal.graph :=
  (P.maximal_graph hk _ _).mpr (P.minimal_weak (P.test_mem x))

omit [CompleteSpace F] in
theorem adjoint_weak (hj : DenseRange P.j) (hk : DenseRange P.k)
    (v : P.maximal.adjoint.domain) : P.dual.Weak v.val (P.maximal.adjoint v) := by
  have ha : (v.val,P.maximal.adjoint v) ∈ P.maximal.adjoint.graph :=
    (P.maximal.adjoint.mem_graph_iff).mpr ⟨v,rfl,rfl⟩
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (P.maximal_dense hj hk),
    Submodule.mem_adjoint_iff] at ha
  exact fun y ↦ (sub_eq_zero.mp (ha _ _ (maximal_test P hk y))).symm

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem maximal_complex (D : Pair W Z F G) (hk : DenseRange P.k) (hl : DenseRange D.k)
    (hj : D.j = P.k) (hs : ∀ y, P.b (D.b y) = 0) :
    P.maximal.toFun.range ≤ D.maximal.ker := by
  rintro _ ⟨v,rfl⟩
  apply graph_zero.mp
  apply (D.maximal_graph hl _ _).mpr
  have hw := (P.maximal_graph hk _ _).mp
    ((P.maximal.mem_graph_iff).mpr ⟨v,rfl,rfl⟩)
  intro y
  rw [hj,hw (D.b y),hs,map_zero,inner_zero_right,inner_zero_left]

end ANNS.ChapterIII.L2Existence
