module

public import Oka.CutExhaustion

/-! The real Fréchet algebra of regular functions on smooth spaces, with restriction maps and compact-open seminorms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)



omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem samples_real (r : ℝ) (a : Coeff A.R U) (K : Compacts U) :
    samples A U (Compact.scalar sm U r * a) K = r • samples A U a K := by
  ext x
  change A.ev x.val (_ * a) = r • A.ev x.val a
  rw [map_mul,Compact.ev_scalar,Complex.real_smul]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem samples_mul (a b : Coeff A.R U) (K : Compacts U) :
    samples A U (a*b) K = samples A U a K * samples A U b K :=
  ContinuousMap.ext fun x => map_mul (A.ev x.val) _ _

def hol (U : Opens X) : Space (Coeff A.R U) := by
  let D := (sampleMetric sm U).some
  let _ := D.d
  let _ : Module ℝ (Coeff A.R U) := Module.compHom _ (scalarHom sm U)
  refine ⟨_,D.d,D.iso,D.emb.isInducing.isTopologicalAddGroup (samples A U),
    ⟨D.emb.isEmbedding.continuous_iff.mpr ?_⟩,D.complete,D.sep⟩
  apply continuous_pi
  intro K
  change Continuous (fun p : ℝ × Coeff A.R U => samples A U (Compact.scalar sm U p.1 * p.2) K)
  simp only [samples_real]
  exact continuous_fst.smul ((continuous_apply K).comp (D.emb.continuous.comp continuous_snd))

theorem hol_emb (U : Opens X) :
    let _ := (hol sm U).metric
    Topology.IsClosedEmbedding (samples A U) :=
  (sampleMetric sm U).some.emb

theorem hol_real (r : ℝ) (a : Coeff A.R U) :
    let _ := (hol sm U).real
    r • a = Compact.scalar sm U r * a := rfl

theorem hol_res (k : L ≤ U) : (hol sm U).cont (hol sm L) (ρ A.R k) := by
  let _ := (hol sm U).metric
  let _ := (hol sm L).metric
  apply (hol_emb sm L).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro K
  have hi : Continuous (Opens.inclusion k) := continuous_subtypeVal.subtype_mk _
  let H := K.map _ hi
  let i : C(K,H) := ⟨fun x => ⟨_,mem_image_of_mem _ x.property⟩,
    (hi.comp continuous_subtypeVal).subtype_mk _⟩
  have eq (a : Coeff A.R U) : samples A L (ρ A.R k a) K = (samples A U a H).comp i :=
    ContinuousMap.ext fun x => A.res k x.val a
  simp only [Function.comp_def,eq]
  exact (ContinuousMap.continuous_precomp i).comp ((continuous_apply H).comp
    (hol_emb sm U).continuous)

theorem hol_zero (x : ℕ → Coeff A.R U) : (hol sm U).zero x ↔ UniformNull A x := by
  let _ := (hol sm U).metric
  unfold Space.zero
  rw [(hol_emb sm U).isInducing.tendsto_nhds_iff,map_zero,tendsto_pi_nhds]
  rfl

def holProfile (U : Opens X) : Profile sm U (Coeff A.R U) := by
  let _ := (hol sm U).metric
  refine ⟨hol sm U,hol_real sm,⟨fun a => ?_⟩,
    ⟨Compacts U,fun K => C(K,ℂ),fun _ => inferInstance,fun _ => inferInstance,
      samples A U,hol_emb sm U⟩,⟨?_,?_⟩⟩
  · apply (hol_emb sm U).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro K
    change Continuous fun x => samples A U (a*x) K
    simp only [samples_mul]
    exact continuous_const.mul ((continuous_apply K).comp (hol_emb sm U).continuous)
  · intro K r x hr
    change ‖samples A U (Compact.scalar sm U r * x) K‖ = r * ‖samples A U x K‖
    rw [samples_real,norm_smul,Real.norm_of_nonneg hr]
  · intro a x z ha hx
    apply (hol_zero sm _).mpr
    intro K
    have h := ((continuous_apply K).comp (hol_emb sm U).continuous).tendsto z
    change Tendsto (fun n => samples A U (a n * x n) K) atTop (𝓝 0)
    simp only [samples_mul]
    simpa only [zero_mul,Function.comp_def] using (ha K).mul (h.comp hx)

def holScalars : Scalars sm :=
  ⟨holProfile sm,fun a => (hol_zero sm a).mp,hol_res sm⟩

def structureTopology : Topologies A (SheafOfModules.unit A.R) where
  S := hol sm
  res := hol_res sm
  real := by
    intro U r a h _ x
    have e : Compact.scalar sm U r = a :=
      A.ext fun y => (Compact.ev_scalar sm r y).trans (h y).symm
    rw [← e]
    exact hol_real sm r x
  mul U := (holProfile sm U).act
  probe U := (holProfile sm U).probes
  norm U := by
    let _ := (hol sm U).metric
    exact (holProfile sm U).action.scalar
  joint U := by
    let _ := (hol sm U).metric
    exact (holProfile sm U).action.joint

end Oka.Grauert.Cut
