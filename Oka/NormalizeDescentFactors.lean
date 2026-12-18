module

public import Oka.NormalizeDescendsAt
public import Oka.NormalizeMap

/-! Descent along the two maps in a factorization, and stability under composition. -/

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
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable {T : Type} [TopologicalSpace T] {C : Functions T}
variable {l : TopCat.of Y ⟶ TopCat.of T} {k : TopCat.of T ⟶ TopCat.of X}
variable {v : Grauert.Map B C l} {w : Grauert.Map C A k} {z : T}

theorem DescendsAt.right (h : DescendsAt u p) (e : l ≫ k = j)
    (v : Grauert.Map B C l) (w : Grauert.Map C A k)
    (t : Function.Surjective l) : DescendsAt w p := by
  have i (y : Y) : k (l y) = j y := congrArg (fun m => m y) e
  intro r g
  obtain ⟨f,hf,b⟩ := h (r ∘ l) fun y hy => pull_hol v (g _ ((i y).trans hy))
  refine ⟨f,hf,?_⟩
  filter_upwards [b] with x hx z hz
  obtain ⟨y,rfl⟩ := t z
  exact hx _ ((i y).symm.trans hz)

theorem DescendsAt.left (h : DescendsAt u (k z)) (e : l ≫ k = j)
    (v : Grauert.Map B C l) (w : Grauert.Map C A k)
    (t : (Fiber k (k z)).Subsingleton) : DescendsAt v z := by
  have i (y : Y) : k (l y) = j y := congrArg (fun m => m y) e
  intro r g
  obtain ⟨f,hf,b⟩ := h r fun y hy => g y (t ((i y).trans hy) rfl)
  refine ⟨_,pull_hol w hf,?_⟩
  filter_upwards [(k.hom.continuous.tendsto z).eventually b] with x hx y hy
  exact hx _ ((i y).symm.trans (congrArg k hy))

theorem DescendsAt.comp (h : DescendsAt w p) (c : IsClosedMap k)
    (d : ∀ x, k x = p → DescendsAt v x) (e : Function.Surjective l) :
    DescendsAt (v.comp w) p := by
  intro r hr
  choose a ha using e
  have g (z : T) (hz : k z = p) :
      Hol C z (r ∘ a) ∧ ∀ᶠ x in 𝓝 z, ∀ y, l y = x → (r ∘ a) x = r y := by
    obtain ⟨f,hf,b⟩ := d z hz r fun y hy => hr y ((congrArg k hy).trans hz)
    have s : f =ᶠ[𝓝 z] r ∘ a := b.mono fun _ i => i _ (ha _)
    refine ⟨hf.congr s,?_⟩
    filter_upwards [s,b] with x hx i y hy using hx.symm.trans (i y hy)
  obtain ⟨f,hf,b⟩ := h _ fun z hz => (g z hz).1
  refine ⟨f,hf,?_⟩
  filter_upwards [b,closed_near c fun z hz => (g z hz).2] with x hx i y hy
  exact (hx (l y) hy).trans (i (l y) hy y rfl)
end Oka.Grauert.Normalize
