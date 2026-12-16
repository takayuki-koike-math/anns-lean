module

public import Oka.CutRelationLimits

/-! Closedness of relations on reduced spaces and the resulting Fréchet topology of sections of any coherent module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d : ℕ}


namespace Charts
variable [Context A]

theorem closed_rows (a : Atlas A) :
    ClosedRows M := by
  intro U I _ s
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨x,hx,h⟩ := mem_closure_iff_seq_limit.mp hy
  have ex (p : U) : ∃ (L : Opens X) (l : L ≤ U), p.val ∈ L ∧
      lin s l (cut l y) = 0 := by
    obtain ⟨W,i,hp,⟨D⟩⟩ := place_near a p.val p.property
    have he (n : ℕ) : lin s i (cut i (x n)) = 0 := by
      rw [← lin_cut s le_rfl (x n) i,show lin s le_rfl (x n) = 0 from hx n,rst_zero]
    have hl (r) : Tendsto (fun n => cut i y r - cut i (x n) r) atTop (𝓝 0) := by
      have hh := tendsto_pi_nhds.mp (((continuous_cut i).tendsto y).comp h) r
      simpa only [Function.comp_def,sub_self] using
        (tendsto_const_nhds (x := cut i y r)).sub hh
    obtain ⟨L,l,hm,eq⟩ := D.pass ⟨p.val,hp⟩ i s (a := cut i y)
      (b := fun n => cut i (x n)) he
      (fun r => D.lift (hl r))
    rw [cut_cut] at eq
    exact ⟨L,l.trans i,hm,eq⟩
  choose L l hp he using ex
  apply local_eq M (A := L) l (fun x hx => ⟨⟨x,hx⟩,hp _⟩)
  intro p
  rw [lin_cut,rst_zero]
  exact he p


theorem system (a : Atlas A) (hM : Coherent A.R M) : Nonempty (System A M) :=
  (charts a hM).some.topology (closed_rows a)

end Charts

open scoped Charts in
theorem coherent_topologies (a : Atlas A) (hM : Coherent A.R M) (sm : Smooth A) :
    Nonempty (Topologies A M) := by
  let _ : Charts.Context A := Charts.ofSmooth sm
  obtain ⟨T⟩ := Charts.system a hM
  let _ : ∀ U, TopologicalSpace (Sec M U) := fun U => (T.H U).t
  let _ : ∀ U, ContinuousSMul (Coeff A.R U) (Sec M U) := T.act
  choose P hn using fun U => Charts.Frechet_probes U (T.H U)
  refine ⟨⟨fun U => (T.H U).space,T.res,?_,fun U => inferInstanceAs
    (ContinuousConstSMul (Coeff A.R U) (Sec M U)),P,hn,?_⟩⟩
  · intro U r a he _ x
    have e : a = Compact.scalar sm U r :=
      A.ext fun p => (he p).trans (Compact.ev_scalar sm r p).symm
    rw [e]
    rfl
  · intro U _ a x z ha hx
    let _ := (hol sm U).metric
    have he : Tendsto a atTop (𝓝 0) := (hol_zero sm a).mpr ha
    simpa only [zero_smul] using he.smul hx

end Oka.Grauert.Cut
