module

public import ANNS.ChapterIII.CollarCompact
public import ANNS.ChapterIII.CollarTransverse
public import ANNS.ChapterIII.CollarInverse

/-! # ANNS III.2.158. Inverse function theorem along the boundary in the product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {f g : X × ℝ → X × ℝ} {z : X × ℝ}

def expr (a : Coordinate A) (f : X × ℝ → X × ℝ) :=
  frame a ∘ f ∘ (frame a).symm

structure AtSection (A : Functions X) (f : X × ℝ → X × ℝ) (z : X × ℝ) : Prop where
  fixed : f z = z
  cont : ContinuousAt f z
  smooth : ∀ a : Coordinate A, z.1 ∈ a.e.source → Germ (expr a f) (frame a z)
  injective : ∀ a : Coordinate A, z.1 ∈ a.e.source →
    ∀ u, fderiv ℝ (expr a f) (frame a z) u = 0 → u = 0

theorem expr_fixed (h : f z = z) (i : z.1 ∈ a.e.source) :
    expr a f (frame a z) = frame a z := by
  have l : z ∈ (frame a).source := ⟨i,trivial⟩
  simp only [expr,Function.comp_apply,(frame a).left_inv l,h]

theorem expr_comp (m : z.1 ∈ a.e.source) (c : ContinuousAt f z) (e : f z = z)
    (g : X × ℝ → X × ℝ) :
    expr a (g ∘ f) =ᶠ[𝓝 (frame a z)] expr a g ∘ expr a f := by
  have l : z ∈ (frame a).source := ⟨m,trivial⟩
  have u : Tendsto f (𝓝 z) (𝓝 z) := by simpa only [e] using c.tendsto
  filter_upwards [(u.comp ((frame a).tendsto_symm l)).eventually
    ((frame a).eventually_left_inverse l)] with y hy
  exact congrArg (fun q => frame a (g q)) hy.symm

namespace AtSection

theorem local_inv (h : AtSection A f z) (d : Coordinates A) : LocallyInvertible f z := by
  obtain ⟨a,m⟩ := d z.1
  let L := frame a
  have l : z ∈ L.source := ⟨m,trivial⟩
  obtain ⟨H,s,e,_⟩ := (h.smooth a m).ift (h.injective a m)
  have y : H (L z) = L z := by rw [e]; exact expr_fixed h.fixed m
  have t : H (L z) ∈ L.target := y.symm ▸ L.map_source l
  refine ⟨(L.trans H).trans L.symm,⟨⟨l,s⟩,t⟩,?_⟩
  have u : Tendsto f (𝓝 z) (𝓝 z) := by simpa only [h.fixed] using h.cont.tendsto
  filter_upwards [L.eventually_left_inverse l,u.eventually (L.eventually_left_inverse l)] with x hx hy
  change f x = L.symm (H (L x))
  rw [e]
  change f x = L.symm (L (f (L.symm (L x))))
  rw [hx,hy]

theorem inverse_germ (h : AtSection A f z) (i : z.1 ∈ a.e.source)
    (c : ContinuousAt g z) (m : g z = z) (u : ∀ᶠ y in 𝓝 z, f (g y) = y) :
    Germ (expr a g) (frame a z) := by
  let L := frame a
  have l : z ∈ L.source := ⟨i,trivial⟩
  obtain ⟨H,s,e,b⟩ := (h.smooth a i).ift (h.injective a i)
  rw [expr_fixed h.fixed i] at b
  apply b.congr
  have r : Tendsto (expr a g) (𝓝 (L z)) (𝓝 (L z)) := by
    have t : Tendsto g (𝓝 z) (𝓝 z) := by simpa only [m] using c.tendsto
    exact (L.continuousAt l).tendsto.comp (t.comp (L.tendsto_symm l))
  filter_upwards [r.eventually (H.open_source.eventually_mem s),expr_comp i c m f,
    (L.tendsto_symm l).eventually u,L.eventually_right_inverse (L.map_source l)] with y hy k q j
  have v : H (expr a g y) = y := by
    rw [e]
    have t : expr a (f ∘ g) y = y := by
      change L (f (g (L.symm y))) = y
      rw [q,j]
    exact k.symm.trans t
  exact (H.left_inv hy).symm.trans (congrArg H.symm v)

end AtSection

end ANNS.ChapterIII.Bumping.Collar

