module

public import Oka.NormalizeProjection
public import Mathlib.Topology.Sheaves.LocalPredicate

/-! Sections on the branch space defined by local weak values. -/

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

/-- Local values of weak functions, including at the added branch points. -/
def Express (A : Functions X) {P : Opens (Branch A)} (s : P → ℂ) : Prop :=
  ∀ w : P, ∃ f, Weak A w.val.base f ∧
    ∀ᶠ z in 𝓝 w.val, ∀ hz : z ∈ P, s ⟨z,hz⟩ = z.val f

def predicate (A : Functions X) :
    TopCat.LocalPredicate (X := TopCat.of (Branch A)) (fun _ => ℂ) where
  pred := Express A
  res := by
    intro P Q i s h x
    obtain ⟨f,hf,e⟩ := h ⟨x.val,i.le x.property⟩
    exact ⟨f,hf,e.mono fun _ t hy => t (i.le hy)⟩
  locality := by
    intro P s h x
    obtain ⟨Q,hq,i,k⟩ := h x
    obtain ⟨f,hf,e⟩ := k ⟨x.val,hq⟩
    refine ⟨f,hf,?_⟩
    filter_upwards [e,Q.isOpen.mem_nhds hq] with z hz hq' _
    exact hz hq'

theorem near_weak (h : Weak A w.base f) : ∀ᶠ z in 𝓝 w, Weak A z.base f :=
  ((continuous_base A).tendsto w).eventually h.near

theorem Express.cont {s : P → ℂ} (h : Express A s) : Continuous s := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨f,hf,e⟩ := h x
  apply ((continuous_val hf).comp (continuous_subtypeVal.continuousAt (x := x))).congr
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually e] with y hy
  exact (hy y.property).symm
end Oka.Grauert.Normalize
