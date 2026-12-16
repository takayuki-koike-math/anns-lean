module

public import Oka.CutClosed

/-! The Fréchet quotient topology is compatible with restriction and joint scalar action. Thus closedness of finite relations suffices for all the analytic estimates. -/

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
variable [Context A]



variable (C : Charts A M)

theorem sub_cont (k : V ≤ U) : Continuous (C.sub k) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (⟨i.val,i.property.trans k⟩ : C.ix U)).comp continuous_subtypeVal

theorem mult_cont (U : Opens X) : Continuous (fun p : Coeff A.R U × C.code U => C.mult p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hc : Continuous (ρ A.R i.property) := cont_res i.property
  exact (hc.comp continuous_fst).mul ((continuous_apply j).comp
    ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)))

theorem act_cont (U : Opens X) [TopologicalSpace (Sec M U)]
    (hc : Continuous (C.project U)) (ho : IsOpenMap (C.project U)) :
    ContinuousSMul (Coeff A.R U) (Sec M U) := by
  let f := Prod.map (id : Coeff A.R U → _) (C.project U)
  have hf : Topology.IsQuotientMap f := (IsOpenMap.prodMap (show IsOpenMap (id : Coeff A.R U → _) from fun s hs => by simpa using hs) ho).isQuotientMap
    (continuous_id.prodMap hc) (Function.Surjective.prodMap Function.surjective_id (C.onto_project U))
  constructor
  apply hf.continuous_iff.mpr
  have e := hc.comp (C.mult_cont U)
  simp only [Function.comp_def,C.mult_eq] at e
  exact e

theorem Frechet_probes (U : Opens X) (H : Frechet (Sec M U)) :
    let _ := H.t
    ∃ P : Summation.Probes (Sec M U), ∀ i (r : ℝ) (x : Sec M U), 0 ≤ r →
      ‖P.j (r • x) i‖ = r * ‖P.j x i‖ := by
  let _ := H.space.metric
  let _ := H.space.iso
  let _ := H.space.complete
  let _ := H.add
  let _ := H.smul
  let _ := H.convex
  exact exists_probes


structure System (A : Functions X) [Context A] (M : SheafOfModules.{0} A.R) where
  H : ∀ U, Frechet (Sec M U)
  res : ∀ {U V : Opens X} (k : V ≤ U), (H U).space.cont (H V).space (rest M k)
  act : ∀ U, let _ := (H U).t; ContinuousSMul (Coeff A.R U) (Sec M U)

include C in
theorem topology (h : ClosedRows M) : Nonempty (System A M) := by
  choose H hc ho using C.frechet h
  let _ : ∀ U, TopologicalSpace (Sec M U) := fun U => (H U).t
  refine ⟨⟨H,?_,fun U => C.act_cont U (hc U) (ho U)⟩⟩
  intro U V k
  apply ((ho U).isQuotientMap (hc U) (C.onto_project U)).continuous_iff.mpr
  have e := (hc V).comp (C.sub_cont k)
  simp only [Function.comp_def,C.sub_eq] at e
  exact e

end Charts

end Oka.Grauert.Cut
