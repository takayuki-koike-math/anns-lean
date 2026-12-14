module

public import ANNS.ChapterI.GraphCoreEnergy

/-! # I.8.63. The maximal distributional operator and its von Neumann adjoint. -/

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
variable (P : Pair V W H K)

def weakGraph : Submodule ℂ (H × K) :=
  ((P.k.prod (P.j.comp P.b)).range).adjoint

theorem weakGraph_iff (u : H) (v : K) : (u,v) ∈ P.weakGraph ↔ P.Weak u v := by
  rw [weakGraph,Submodule.mem_adjoint_iff]
  constructor
  · exact fun h y ↦ (sub_eq_zero.mp (h _ _ ⟨y,rfl⟩)).symm
  · intro h a b hab
    obtain ⟨y,hy⟩ := hab
    have ha : P.k y=a := congrArg Prod.fst hy
    have hb : P.j (P.b y)=b := congrArg Prod.snd hy
    rw [← ha,← hb]
    exact sub_eq_zero.mpr (h y).symm

/-- The maximal distributional realization. -/
def maximal : Operator.Map H K := P.weakGraph.toLinearPMap

theorem maximal_graph (hd : DenseRange P.k) (u : H) (v : K) :
    (u,v) ∈ P.maximal.graph ↔ P.Weak u v := by
  rw [maximal,Submodule.toLinearPMap_graph_eq,P.weakGraph_iff]
  rintro ⟨a,b⟩ hb ha
  change a=0 at ha
  subst a
  apply P.weak_unique hd ((P.weakGraph_iff 0 b).mp hb)
  intro y
  simp

theorem maximal_dense (hj : DenseRange P.j) (hk : DenseRange P.k) :
    Dense (P.maximal.domain : Set H) := by
  apply Dense.mono (s₁:=range P.j) _ hj
  rintro _ ⟨x,rfl⟩
  rw [SetLike.mem_coe,LinearPMap.mem_domain_iff]
  exact ⟨P.k (P.a x),(P.maximal_graph hk _ _).mpr (P.minimal_weak (P.test_mem x))⟩

variable [CompleteSpace H] [CompleteSpace K]

theorem maximal_adjoint (hj : DenseRange P.j) (hk : DenseRange P.k)
    (c : V → V) (hc : ∀ x,P.a (c x)=0)
    (h : NoDefect P.j (fun x ↦ P.b (P.a x)+c x)) :
    P.maximal.adjoint=P.dual.maximal := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (P.maximal_dense hj hk)]
  ext ⟨v,u⟩
  rw [Submodule.mem_adjoint_iff,P.dual.maximal_graph hj]
  constructor
  · intro he x
    have hx : (P.j x,P.k (P.a x)) ∈ P.maximal.graph :=
      (P.maximal_graph hk _ _).mpr (P.minimal_weak (P.test_mem x))
    exact (sub_eq_zero.mp (he _ _ hx)).symm
  · intro hw a b hab
    obtain ⟨f,hf,hf'⟩ := P.approximate (P.weak_mem hk c hc h ((P.maximal_graph hk _ _).mp hab))
    apply sub_eq_zero.mpr
    exact tendsto_nhds_unique (hf'.inner tendsto_const_nhds)
      ((hf.inner (tendsto_const_nhds (x:=u))).congr (fun i ↦ hw (f i)))
end Pair

end ANNS.GraphCore
