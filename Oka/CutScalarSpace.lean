module

public import Oka.CutCharts
public import Oka.CutClosedGraph

/-! Pointwise criteria for continuity of scalar pullbacks. The topology need not be given by uniform convergence on compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U L V : Opens X} {I J : Type} [Fintype I] [Fintype J]
namespace Charts


class Context (A : Functions X) where
  S : ∀ U, Space (Coeff A.R U)
  ground : ∀ U, ℝ →+* Coeff A.R U
  value : ∀ {U : Opens X} (p : U) r, A.ev p (ground U r) = (r : ℂ)
  real : ∀ U, let _ := (S U).real
    ∀ (r : ℝ) (a : Coeff A.R U), r • a = ground U r * a
  eval : ∀ {U : Opens X}, let _ := (S U).metric
    ∀ p : U, Continuous (A.ev p)
  mul : ∀ U, let _ := (S U).metric; ContinuousMul (Coeff A.R U)
  convex : ∀ U, let _ := (S U).metric; let _ := (S U).real
    LocallyConvexSpace ℝ (Coeff A.R U)

abbrev ofSmooth [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (sm : Smooth A) : Context A where
  S := hol sm
  ground := scalarHom sm
  value p r := Compact.ev_scalar sm r p
  real U := hol_real sm
  eval := hol_cont_ev sm
  mul U := by
    let _ := (hol sm U).metric
    constructor
    apply (hol_emb sm U).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro K
    change Continuous (fun x : Coeff A.R U × Coeff A.R U => samples A U (x.1*x.2) K)
    simp only [samples_mul]
    have hc := (continuous_apply K).comp (hol_emb sm U).continuous
    exact (hc.comp continuous_fst).mul (hc.comp continuous_snd)
  convex U := by
    let _ := (hol sm U).metric
    let _ := (hol sm U).real
    let f : Coeff A.R U →ₗ[ℝ] Values U := {
      __ := samples A U
      map_smul' := fun r a => funext (samples_real sm r a) }
    have h : Topology.IsInducing f := (hol_emb sm U).isInducing
    exact h.locallyConvexSpace

variable [Context A]
abbrev scalars (A : Functions X) [Context A] := Context.S (A := A)
abbrev ground (A : Functions X) [Context A] := Context.ground (A := A)
scoped instance realCoeff (U : Opens X) : Module ℝ (Coeff A.R U) :=
  (scalars A U).real
scoped instance realModule (U : Opens X) : Module ℝ (Sec M U) :=
  Module.compHom _ (ground A U)
scoped instance metricCoeff (U : Opens X) : MetricSpace (Coeff A.R U) :=
  (scalars A U).metric
scoped instance topCoeff (U : Opens X) : IsTopologicalAddGroup (Coeff A.R U) :=
  (scalars A U).add
scoped instance scalarCoeff (U : Opens X) : ContinuousSMul ℝ (Coeff A.R U) :=
  (scalars A U).scalar
scoped instance completeCoeff (U : Opens X) : CompleteSpace (Coeff A.R U) :=
  (scalars A U).complete
scoped instance countCoeff (U : Opens X) : SecondCountableTopology (Coeff A.R U) := by
  let _ := (scalars A U).separable
  infer_instance
scoped instance uniformCoeff (U : Opens X) : IsUniformAddGroup (Coeff A.R U) := by
  let _ := (scalars A U).iso
  exact uniform_group

scoped instance convexCoeff (U : Opens X) : LocallyConvexSpace ℝ (Coeff A.R U) :=
  Context.convex U
scoped instance mulCoeff (U : Opens X) : ContinuousMul (Coeff A.R U) := Context.mul U

theorem res_ground (i : L ≤ U) (r : ℝ) : ρ A.R i (ground A U r) = ground A L r :=
  A.ext fun p => by rw [A.res,ground,Context.value,Context.value]

theorem cont_ev (p : U) : Continuous (A.ev p) := Context.eval p

theorem test_cont {E : Type} [AddCommGroup E] (D : Space E) (f : E →+ Coeff A.R U)
    (hf : let _ := D.metric; ∀ p : U, Continuous (fun a => A.ev p (f a))) :
    D.cont (scalars A U) f := by
  let _ := D.metric
  apply Space.closed_graph
  apply isClosed_of_closure_subset
  intro z hz
  apply A.ext
  intro p
  apply closure_minimal _ (isClosed_eq ((hf p).comp continuous_fst)
    ((cont_ev p).comp continuous_snd)) hz
  exact fun _ e => congrArg (A.ev p) e

theorem cont_res (i : L ≤ U) : Continuous (ρ A.R i) := by
  apply test_cont (scalars A U) (ρ A.R i).toAddMonoidHom
  intro _ p
  change Continuous fun a => A.ev p (ρ A.R i a)
  simp only [A.res]
  exact cont_ev _

end Charts

end Oka.Grauert.Cut
