module

public import Oka.ForsterPoint
public import Oka.CutJetControl

/-! The continuous open operator given by a constant and the generators of a point ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cut Cut.Charts
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
variable {p : X}
open scoped Cut.Charts

def const (a : Atlas A) (U : Opens X) : ℂ →+* Coeff A.R U :=
  (ρ A.R le_top).comp a.scalars

theorem ev_const (a : Atlas A) (x : U) (z : ℂ) : A.ev x (const a U z) = z := by
  rw [const,RingHom.comp_apply,A.res,a.ev_scalars]

theorem const_cont [Context A] (a : Atlas A) (U : Opens X) :
    Continuous (const a U) := by
  apply by_values (const a U).toAddMonoidHom
  intro x
  change Continuous fun z => A.ev x (const a U z)
  simp only [ev_const]
  exact continuous_id

def assemble (a : Atlas A) (v : I → Coeff A.R U) :
    ℂ × (I → Coeff A.R U) →+ Coeff A.R U where
  toFun u := const a U u.1 + ∑ i, u.2 i * v i
  map_zero' := by simp
  map_add' := by
    intro u w
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    abel

theorem onto (a : Atlas A) {x : U} {v : I → Coeff A.R U} (h : PointGenerators x v) :
    Function.Surjective (assemble a v) := by
  intro s
  obtain ⟨t,e⟩ := h.solve (s - const a U (A.ev x s)) (by rw [map_sub,ev_const,sub_self])
  refine ⟨(A.ev x s,t),?_⟩
  change const a U (A.ev x s) + ∑ i, t i * v i = s
  rw [e,add_sub_cancel]

theorem cont [Context A] (a : Atlas A) (v : I → Coeff A.R U) :
    Continuous (assemble a v) := by
  change Continuous (fun u : ℂ × (I → Coeff A.R U) => const a U u.1 + ∑ i, u.2 i * v i)
  have h := const_cont a U
  fun_prop
end Oka.Grauert.Forster
