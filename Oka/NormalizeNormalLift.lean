module

public import Oka.NormalizeExceptional

/-! The canonical inverse at normal points is continuous there and pulls germs back holomorphically. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

theorem NormalAt.unique (h : NormalAt A w.base) (e : w.base = z.base) : w = z := by
  apply w.ext e
  intro f hf
  obtain ⟨g,hg,t⟩ := h f hf
  rw [w.eval_congr hf t,w.eval_hol hg]
  have i : Weak A z.base f := e ▸ hf
  rw [z.eval_congr i (show f =ᶠ[𝓝[reg A] z.base] g by rwa [← e]),
    z.eval_hol (show Hol A z.base g by rwa [← e]),e]

theorem NormalAt.lift_eq (h : NormalAt A w.base) (a : Atlas A) : lift a w.base = w :=
  (h.unique (base_lift a w.base).symm).symm

theorem NormalAt.values (h : NormalAt A p) (a : Atlas A) (hf : Weak A p f) :
    Hol A p (fun x => (lift a x).val f) := by
  obtain ⟨g,hg,e⟩ := h f hf
  apply hg.congr
  filter_upwards [values_agree hf e,hg.near] with x hx hr
  rw [hx _ (base_lift a x),(lift a x).eval_hol
    (show Hol A (lift a x).base g by rwa [base_lift]),base_lift]

theorem NormalAt.continuous (h : NormalAt A p) (a : Atlas A) :
    ContinuousAt (lift a) p := by
  apply tends_to_branch
  · simp only [base_lift]; exact tendsto_id
  intro f hf
  rw [base_lift] at hf
  exact (h.values a hf).continuousAt

theorem NormalAt.pull (h : NormalAt A p) (a : Atlas A) (t : Hol (functions A) (lift a p) b) :
    Hol A p (b ∘ lift a) := by
  obtain ⟨f,hf,e⟩ := hol_iff.mp t
  rw [base_lift] at hf
  exact (h.values a hf).congr ((h.continuous a).tendsto.eventually e.symm)
end Oka.Grauert.Normalize
