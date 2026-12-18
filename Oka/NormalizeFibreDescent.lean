module

public import Oka.NormalizeFibreBound

/-! Holomorphicity along a full fibre gives a weakly holomorphic germ downstairs, with the original branch values. -/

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

/-- Simultaneous descent along all branches at a point, unique on the regular part. -/
theorem weak_of_fibre (a : Atlas A)
    (h : ∀ w : Branch A, w.base = p → Hol (functions A) w b) :
    Weak A p (b ∘ lift a) := by
  obtain ⟨C,hC,e⟩ := fibre_bound a (fun w hw => (h w hw).continuousAt)
  refine ⟨C,hC,?_⟩
  filter_upwards [e,fibre_near (fun w hw => (h w hw).near)] with x hx j r
  have i := base_lift a x
  have k := hol_lift a (j _ i) (show (lift a x).base ∈ reg A by rwa [i])
  exact ⟨by rwa [i] at k,hx _ i⟩

theorem recover_value (a : Atlas A) (h : Hol (functions A) w b)
    (hf : Weak A w.base f) (e : f =ᶠ[𝓝[reg A] w.base] b ∘ lift a) :
    w.val f = b w := by
  apply agree_at a (continuous_val hf) h.continuousAt
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [near_weak hf,((continuous_base A).tendsto w).eventually
    (eventually_nhdsWithin_iff.mp e)] with z hz i hr
  exact (z.eval_hol (hz.hol hr)).trans ((i hr).trans (congrArg b (regular_unique a hr)))

theorem eval_descend (a : Atlas A)
    (h : ∀ z : Branch A, z.base = w.base → Hol (functions A) z b) :
    w.val (b ∘ lift a) = b w :=
  recover_value a (h w rfl) (weak_of_fibre a h) EventuallyEq.rfl
end Oka.Grauert.Normalize
