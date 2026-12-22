module

public import ANNS.ChapterIII.WeierstrassAugment

/-! # Adjoining the ordered real parts of all roots, including nonreal ones -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f : X → E} {a : E → Fin n → ℂ}

/-- Adding the proposed height as a new real root puts it and every
original height into a single larger ordered list. -/
theorem selected_height [PreconnectedSpace Y] {b : Y → Fin n → ℂ}
    (hb : Continuous b) {v : Y → ℝ} (hv : Continuous v)
    (ht : ∀ k, ∀ y z, pairTest (fun t => augment (b t,v t)) k y = 0 ↔
      pairTest (fun t => augment (b t,v t)) k z = 0)
    (i : Fin n) (y z : Y) (he : v y = heights (b y) i) : v z = heights (b z) i := by
  let c (t : Y) := augment (b t,v t)
  have hc : Continuous c := continuous_pi fun j =>
    (continuous_iff_continuousAt.mpr (fun p => (analytic_augment p j).continuousAt)).comp
      (hb.prodMk hv)
  have h₁ (t) : ∃ j, v t = height c j t := (augment_heights (b t,v t) i).1
  have h₂ (t) : ∃ j, height b i t = height c j t := (augment_heights (b t,v t) i).2
  obtain ⟨j,hj⟩ := h₁ y
  exact (branch_height hc ht v hv h₁ j y z hj).trans
    (branch_height hc ht (height b i) (height_continuous hb i) h₂ j y z (he.symm.trans hj)).symm

theorem Presented.add_heights (h : Presented f) (ha : ∀ x, AnalyticAt ℝ a (f x)) :
    Presented (fun x => (f x,heights (a (f x)))) := by
  let F := Fin n → ℝ
  let w (i : Fin n) (p : E × F) := (a p.1,p.2 i)
  let A (i : Fin n) := augment ∘ w i
  let Q (y z : E × F) := ∀ i k, pairTest (A i) k y = 0 ↔ pairTest (A i) k z = 0
  have hf := h.1.continuous
  have hc : Continuous (fun x => a (f x)) :=
    continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt.comp hf.continuousAt
  have hr (x : X) : Rule (f x,heights (a (f x))) Q := by
    let p := (f x,heights (a (f x)))
    apply Rule.all (P := fun i y z => ∀ k, pairTest (A i) k y = 0 ↔ pairTest (A i) k z = 0)
    intro i
    have hw : AnalyticAt ℝ (w i) p :=
      ((ha x).comp_of_eq ((ContinuousLinearMap.fst ℝ E F).analyticAt p) rfl).prod
        (((ContinuousLinearMap.proj i : F →L[ℝ] ℝ).analyticAt _).comp
          ((ContinuousLinearMap.snd ℝ E F).analyticAt _))
    have hm (j) : AnalyticAt ℝ (fun y => A i y j) p := (analytic_augment _ j).comp hw
    apply Rule.all (P := fun k y z => pairTest (A i) k y = 0 ↔ pairTest (A i) k z = 0)
    exact fun k => equal_rule (analytic_pairTest (a := A i) hm k) analyticAt_const
  refine h.extend ((heights_continuous n).comp hc) hr ?_
  intro D _ _ u v hu hv ht y z he
  funext i
  exact selected_height (hc.comp hu) ((continuous_apply i).comp hv)
    (fun k y z => ht y z i k) i y z (congrFun he i)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
