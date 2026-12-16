module

public import Oka.CutProfiles
public import Oka.CutCompact

/-! Finite dependent products of section spaces. The terms on different intersections may have different types. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Summation
variable {I : Type} [Fintype I] {E F : I → Type}
variable [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (F i)]


def Space.family (D : ∀ i, Space (E i)) : Space (∀ i, E i) :=
  let _ : ∀ i, Module ℝ (E i) := fun i => (D i).real
  let _ : ∀ i, MetricSpace (E i) := fun i => (D i).metric
  let _ : ∀ i, IsIsometricVAdd (E i) (E i) := fun i => (D i).iso
  let _ : ∀ i, IsTopologicalAddGroup (E i) := fun i => (D i).add
  let _ : ∀ i, ContinuousSMul ℝ (E i) := fun i => (D i).scalar
  let _ : ∀ i, CompleteSpace (E i) := fun i => (D i).complete
  let _ : ∀ i, SeparableSpace (E i) := fun i => (D i).separable
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

def probes [∀ i, TopologicalSpace (E i)] (P : ∀ i, Probes (E i)) : Probes (∀ i, E i) := by
  let T (i : Σ a, (P a).ι) := (P i.1).T i.2
  let _ : ∀ i, NormedAddCommGroup (T i) := fun i => (P i.1).ng i.2
  let j : (∀ i, E i) →+ ∀ i, T i := {
    toFun := fun x i => (P i.1).j (x i.1) i.2
    map_zero' := funext fun i => by simp
    map_add' := fun x y => funext fun i => by simp }
  let e : (∀ a, ∀ i, (P a).T i) ≃ₜ (∀ i, T i) := {
    toFun := fun x i => x i.1 i.2
    invFun := fun x a b => x ⟨a,b⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)
    continuous_invFun := continuous_pi fun a => continuous_pi fun k => continuous_apply _ }
  exact ⟨_,T,_,(fun i => (P i.1).complete i.2),j,
    e.isClosedEmbedding.comp (Topology.IsClosedEmbedding.piMap (fun i => (P i).emb))⟩

open Stein Transfer
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {sm : Montel.Smooth B}
variable {V : Opens Y}

def Profile.family [∀ i, Module (Coeff B.R V) (E i)]
    (P : ∀ i, Profile sm V (E i)) : Profile sm V (∀ i, E i) where
  S := Space.family (fun i => (P i).S)
  real r x := funext fun i => (P i).real r (x i)
  act := by
    let _ : ∀ i, MetricSpace (E i) := fun i => (P i).S.metric
    let _ : ∀ i, ContinuousConstSMul (Coeff B.R V) (E i) := fun i => (P i).act
    exact inferInstanceAs (ContinuousConstSMul (Coeff B.R V) (∀ i, E i))
  probes := by
    let _ : ∀ i, MetricSpace (E i) := fun i => (P i).S.metric
    exact Cut.probes (fun i => (P i).probes)
  action := by
    let _ : ∀ i, MetricSpace (E i) := fun i => (P i).S.metric
    constructor
    · intro i r x hr
      exact (P i.1).action.scalar i.2 r (x i.1) hr
    · intro a x z ha hx
      exact tendsto_pi_nhds.mpr fun i =>
        (P i).action.joint a (fun n => x n i) (z i) ha (((continuous_apply i).tendsto z).comp hx)

variable {D : ∀ i, Space (E i)} {T : ∀ i, Space (F i)}

theorem family_cont {f : ∀ i, E i → F i} (h : ∀ i, (D i).cont (T i) (f i)) :
    (Space.family D).cont (Space.family T) (fun x i => f i (x i)) := by
  let _ : ∀ i, MetricSpace (E i) := fun i => (D i).metric
  let _ : ∀ i, MetricSpace (F i) := fun i => (T i).metric
  exact continuous_pi fun i => (show Continuous _ from h i).comp (continuous_apply i)

theorem family_compact {f : ∀ i, E i → F i} (h : ∀ i, CompactMap (D i) (T i) (f i)) :
    CompactMap (Space.family D) (Space.family T) (fun x i => f i (x i)) := by
  let _ : ∀ i, MetricSpace (E i) := fun i => (D i).metric
  let _ : ∀ i, MetricSpace (F i) := fun i => (T i).metric
  choose K hK hf using h
  refine ⟨univ.pi K,isCompact_univ_pi hK,?_⟩
  have e : ∀ᶠ x : (∀ i, E i) in 𝓝 0, ∀ i : I, f i (x i) ∈ K i :=
    eventually_all.mpr (fun i => (continuous_apply i).tendsto (0 : ∀ i, E i) (hf i))
  filter_upwards [e] with x hx i _
  exact hx i

end Oka.Grauert.Cut
