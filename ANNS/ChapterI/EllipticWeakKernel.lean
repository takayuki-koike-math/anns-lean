module

public import ANNS.ChapterI.EllipticReducedSpectrum

/-! # ANNS I.8.32 — homogeneous weak regularity suffices for self-adjointness

Smooth tests determine the adjoint. With closed range and formal symmetry,
only the domain of weak solutions of the homogeneous equation needs to be
checked. The inhomogeneous adjoint domain is recovered by subtraction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology
open scoped ComplexOrder

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j P : V →L[ℂ] H)

variable {S : Type*} (ι : S → V)

omit [CompleteSpace H] in
theorem realization_dense (hj : Injective j) (hd : DenseRange j) :
    Dense ((realization j P).domain : Set H) := by
  refine hd.mono ?_
  rintro _ ⟨u,rfl⟩
  rw [SetLike.mem_coe,LinearPMap.mem_domain_iff,realization_graph j P hj]
  exact ⟨P u,u,rfl⟩

theorem adjoint_graph_on_core (hj : Injective j) (hd : DenseRange j)
    (hi : DenseRange ι) (x y : H) :
    (x,y) ∈ (realization j P).adjoint.graph ↔
      ∀ f : S, inner ℂ (P (ι f)) x = inner ℂ (j (ι f)) y := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (realization_dense j P hj hd),
    realization_graph j P hj,Submodule.mem_adjoint_iff]
  constructor
  · exact fun h f ↦ sub_eq_zero.mp (h _ _ ⟨ι f,rfl⟩)
  · rintro h a b ⟨v,hv⟩
    have ha : j v = a := congrArg Prod.fst hv
    have hb : P v = b := congrArg Prod.snd hv
    rw [← ha,← hb]
    apply sub_eq_zero.mpr
    exact hi.induction_on (p := fun u ↦ inner ℂ (P u) x = inner ℂ (j u) y) v
      (isClosed_eq (by fun_prop) (by fun_prop)) h

omit [CompleteSpace H] in
theorem symmetric_on_core (hi : DenseRange ι)
    (hs : ∀ f g, inner ℂ (P (ι f)) (j (ι g)) = inner ℂ (j (ι f)) (P (ι g))) (u v : V) :
    inner ℂ (P u) (j v) = inner ℂ (j u) (P v) := by
  refine hi.induction_on (p := fun a ↦ inner ℂ (P a) (j v) = inner ℂ (j a) (P v)) u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  exact hi.induction_on (p := fun a ↦ inner ℂ (P (ι f)) (j a) = inner ℂ (j (ι f)) (P a))
    v (isClosed_eq (by fun_prop) (by fun_prop)) (hs f)

omit [CompleteSpace H] in
theorem weakKernel_eq (hd : DenseRange j)
    (hs : ∀ u v, inner ℂ (P u) (j v) = inner ℂ (j u) (P v))
    (hw : ∀ y, (∀ f, inner ℂ (P (ι f)) y = 0) → y ∈ range j) :
    P.rangeᗮ = ambientKernel j P := by
  ext y
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := hw y fun f ↦ h _ ⟨ι f,rfl⟩
    refine ⟨v,?_,rfl⟩
    change P v = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact hd.induction_on (p := fun a ↦ inner ℂ a (P v) = 0) (P v)
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ (hs u v).symm.trans (h _ ⟨u,rfl⟩)
  · rintro ⟨v,hv,rfl⟩ _ ⟨u,rfl⟩
    change inner ℂ (P u) (j v) = 0
    rw [hs,show P v = 0 from hv,inner_zero_right]

end ANNS.EllipticEstimate
