module

public import Oka.CutCylinder

/-! An extension on a graph which vanishes on a prescribed cylinder. A single application of Cartan extension to the union suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan
variable {I : Type} [Fintype I]
variable {S : Set (I → ℂ)} {f g : (I → ℂ) → ℂ}


def cross (S : Set (I → ℂ)) (f : (I → ℂ) → ℂ) : Set ((I → ℂ) × ℂ) :=
  {p | (p.1 ∈ S ∨ f p.1 = p.2) ∧ p ∈ tube (I → ℂ)}

theorem cross_analytic {p : (I → ℂ) × ℂ} (hp : p ∈ tube (I → ℂ))
    (ha : Second.AnalyticSetAt S p.1) (hf : AnalyticAt ℂ f p.1) :
    Second.AnalyticSetAt (cross S f) p := by
  obtain ⟨n,u,hu,he⟩ := ha
  let v (i : Fin n) (x : (I → ℂ) × ℂ) := u i x.1 * (f x.1 - x.2)
  apply join_equations v
  · intro i
    exact ((hu i).comp analyticAt_fst).mul ((hf.comp analyticAt_fst).sub analyticAt_snd)
  filter_upwards [(continuous_fst.tendsto p).eventually he,(tube (I → ℂ)).isOpen.mem_nhds hp]
    with x hx h
  constructor
  · rintro ⟨a|a,_⟩ i
    · simp [v,hx.mp a i]
    · simp [v,a]
  · intro e
    refine ⟨or_iff_not_imp_right.mpr fun h' => hx.mpr fun i => ?_,h⟩
    exact (mul_eq_zero.mp (e i)).resolve_right (sub_ne_zero.mpr h')

theorem interpolate (ha : ∀ v, Second.AnalyticSetAt S v) (hf : ∀ v, AnalyticAt ℂ f v)
    (hg : ∀ v, ‖f v‖ < 1 → AnalyticAt ℂ g v)
    (hz : ∀ v ∈ S, ‖f v‖ < 1 → g v = 0) :
    ∃ F : (I → ℂ) × ℂ → ℂ, AnalyticOnNhd ℂ F (tube (I → ℂ)) ∧
      (∀ v ∈ S, ∀ w : ℂ, ‖w‖ < 1 → F (v,w) = 0) ∧
      ∀ v, ‖f v‖ < 1 → F (v,f v) = g v := by
  let b (p : (I → ℂ) × ℂ) := if f p.1 = p.2 then g p.1 else 0
  have h : LocalRestriction (cross S f) b := by
    intro p hp
    by_cases e : f p.1 = p.2
    · have hm : ‖f p.1‖ < 1 := e.symm ▸ (show ‖p.2‖ < 1 from hp.2)
      refine ⟨g ∘ Prod.fst,(hg p.1 hm).comp analyticAt_fst,?_⟩
      have ht : ContinuousAt (fun x : (I → ℂ) × ℂ => f x.1) p :=
        (hf p.1).continuousAt.comp continuous_fst.continuousAt
      filter_upwards [ht.norm.eventually (gt_mem_nhds hm)] with y hy hy'
      change g y.1 = if f y.1 = y.2 then g y.1 else 0
      split
      · rfl
      · rename_i hn
        exact hz _ (hy'.1.resolve_right hn) hy
    · refine ⟨fun _ => 0,analyticAt_const,?_⟩
      have ht : ContinuousAt (fun x : (I → ℂ) × ℂ => f x.1 - x.2) p :=
        ((hf p.1).continuousAt.comp continuous_fst.continuousAt).sub continuous_snd.continuousAt
      filter_upwards [ht.eventually_ne (sub_ne_zero.mpr e)] with y hy _
      exact (ite_eq_right (sub_ne_zero.mp hy)).symm
  obtain ⟨F,hF,he⟩ := domain_extension_of_germs (tube_convex I) (S := cross S f) (fun _ h => h.2)
    (fun p hp => cross_analytic hp (ha _) (hf _)) h
  refine ⟨F,hF,?_,fun v hv => (he (show (v,f v) ∈ cross S f from ⟨Or.inr rfl,hv⟩)).trans
    (ite_eq_left rfl)⟩
  intro v hv w hw
  rw [he (show (v,w) ∈ cross S f from ⟨Or.inl hv,hw⟩)]
  change (if f v = w then g v else 0) = 0
  split
  · rename_i he
    exact hz v hv (he.symm ▸ hw)
  · rfl

end Oka.Grauert.Cut
