module

public import Oka.CutProfiles

/-! Profiles of closed submodules, including the kernel of the augmented differential. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]
variable [Module (Coeff A.R V) E] [Module (Coeff A.R V) F]


namespace Profile

def sub (P : Profile sm V E) (K : Submodule (Coeff A.R V) E)
    (hc : let _ := P.S.metric; IsClosed (K : Set E)) : Profile sm V K := by
  let _ := P.S.metric
  let _ := P.S.real
  let _ := P.S.add
  let _ := P.S.iso
  let _ := P.S.scalar
  let _ := P.S.complete
  let _ := P.S.separable
  let _ := P.act
  let L : Submodule ℝ E := {
    __ := K.toAddSubmonoid
    smul_mem' := fun r x hx => by rw [P.real]; exact K.smul_mem _ hx }
  let _ : Module ℝ K := inferInstanceAs (Module ℝ L)
  let _ : IsIsometricVAdd K K := ⟨fun a x y => isometry_add_left a.val x.val y.val⟩
  let _ : CompleteSpace K := (show IsClosed (K : Set E) from hc).isComplete.completeSpace_coe
  let D : Space K :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstanceAs (ContinuousSMul ℝ L),inferInstance,inferInstance⟩
  let Q : Probes K := ⟨P.probes.ι,P.probes.T,P.probes.ng,P.probes.complete,
    P.probes.j.comp K.subtype.toAddMonoidHom,
    P.probes.emb.comp (Topology.IsClosedEmbedding.subtypeVal hc)⟩
  refine ⟨D,fun r x => Subtype.ext (P.real r x.val),
    inferInstanceAs (ContinuousConstSMul (Coeff A.R V) K),Q,?_,?_⟩
  · exact fun i r x hr => P.action.scalar i r x.val hr
  · intro a x z ha hx
    exact tendsto_subtype_rng.mpr (P.action.joint a (fun n => (x n).val) z.val ha
      (tendsto_subtype_rng.mp hx))

variable {P : Profile sm V E} {Q : Profile sm V F}

theorem lin (P : Profile sm V E) (Q : Profile sm V F) (f : E →ₗ[Coeff A.R V] F) :
    P.S.linear Q.S f := by
  let _ := P.S.real
  let _ := Q.S.real
  intro r x
  rw [P.real,Q.real,map_smul]

theorem mul_cont (P : Profile sm V E) (a : Coeff A.R V) :
    let _ := P.S.metric
    Continuous (fun x : E => a • x) := by
  let _ := P.S.metric
  let _ := P.act
  exact continuous_const_smul a

theorem bound [LocallyCompactSpace Y] [SecondCountableTopology Y] {z : ℕ → E}
    (h : P.S.zero z) :
    let _ := P.S.metric
    Bounded P.probes (Gauge.mult z) (Montel.gauge (sm V).some) := by
  let _ := P.S.metric
  exact P.action.bounded h

end Profile

end Oka.Grauert.Cut
