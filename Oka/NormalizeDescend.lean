module

public import Oka.NormalizeIsolate

/-! Descend bounded holomorphic functions from one sheet, using zero on the other branches. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {b c : Branch A → ℂ}

theorem BoundedHol.descend [T2Space X] (a : Atlas A) (h : BoundedHol A w b) :
    ∃ f, Weak A w.base f ∧ b =ᶠ[𝓝[main A] w] fun z => z.val f := by
  obtain ⟨C,hC,t⟩ := h
  obtain ⟨U,hw,u,ht⟩ := isolate a w t
  let f (x : X) := if lift a x ∈ U then b (lift a x) else 0
  have hf : Weak A w.base f := by
    refine ⟨C,hC,?_⟩
    filter_upwards [ht] with y hy hr
    have i := (continuous_lift a hr).tendsto
    rcases hy (lift a y) (base_lift a y) with e|e
    · have r : lift a y ∈ main A := by
        change (lift a y).base ∈ reg A
        rwa [base_lift]
      obtain ⟨q,m⟩ := u _ e r
      have k := hol_lift a q r
      rw [base_lift] at k
      refine ⟨k.congr ?_,by rwa [show f y = b (lift a y) from ite_eq_left e]⟩
      filter_upwards [i.eventually (U.isOpen.eventually_mem e)] with x hx
      exact (ite_eq_left hx).symm
    · refine ⟨hol_zero.congr ?_,?_⟩
      · filter_upwards [i.eventually e] with x hx
        exact (ite_eq_right hx).symm
      rw [show f y = 0 from ite_eq_right e.self_of_nhds,norm_zero]
      exact hC
  refine ⟨f,hf,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [U.isOpen.mem_nhds hw,near_weak hf] with z hz hs hr
  rw [z.eval_hol (hs.hol hr)]
  have j : lift a z.base ∈ U := by rwa [regular_unique a hr]
  exact (congrArg b (regular_unique a hr)).symm.trans (ite_eq_left j).symm

theorem BoundedHol.extend [T2Space X] (a : Atlas A) (h : BoundedHol A w b) :
    ∃ c, Hol (functions A) w c ∧ b =ᶠ[𝓝[main A] w] c := by
  obtain ⟨f,hf,e⟩ := h.descend a
  exact ⟨_,hol_val hf,e⟩
end Oka.Grauert.Normalize
