module

public import ANNS.ChapterIII.CollarAtSection

/-! # ANNS III.2.158. Smooth product inverses near a compact section -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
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
variable {S : Set (X × ℝ)} {e h : OpenPartialHomeomorph (X × ℝ) (X × ℝ)}

/-- Smooth in the product chart on a neighbourhood, with an inverse
    smooth on a neighbourhood as well. -/
structure SmoothAlong (A : Functions X) (S : Set (X × ℝ))
    (e : OpenPartialHomeomorph (X × ℝ) (X × ℝ)) : Prop where
  mem : S ⊆ e.source
  fixed : ∀ x ∈ S, e x = x
  smooth : ∀ x ∈ S, ∀ a : Coordinate A, x.1 ∈ a.e.source →
    Germ (expr a e) (frame a x)
  inverse : ∀ x ∈ S, ∀ a : Coordinate A, x.1 ∈ a.e.source →
    Germ (expr a e.symm) (frame a x)

namespace SmoothAlong
theorem symm (s : SmoothAlong A S e) : SmoothAlong A S e.symm := by
  refine ⟨?_,?_,s.inverse,s.smooth⟩
  · intro x hx
    change x ∈ e.target
    simpa only [s.fixed x hx] using e.map_source (s.mem hx)
  intro x hx
  simpa only [s.fixed x hx] using e.left_inv (s.mem hx)

theorem comp (l : SmoothAlong A S h) (s : SmoothAlong A S e) :
    ∀ x ∈ S, ∀ a : Coordinate A, x.1 ∈ a.e.source →
      Germ (expr a (h ∘ e)) (frame a x) := by
  intro x hx a m
  exact ((l.smooth x hx a m).comp_eq (s.smooth x hx a m) (expr_fixed (s.fixed x hx) m)).congr
    (expr_comp m (e.continuousAt (s.mem hx)) (s.fixed x hx) h)

theorem trans (s : SmoothAlong A S e) (l : SmoothAlong A S h) :
    SmoothAlong A S (e.trans h) := by
  have i := l.comp s
  have r := s.symm.comp l.symm
  refine ⟨?_,?_,i,r⟩
  · intro x hx
    exact ⟨s.mem hx,show e x ∈ h.source by rw [s.fixed x hx]; exact l.mem hx⟩
  intro x hx
  rw [OpenPartialHomeomorph.trans_apply,s.fixed x hx,l.fixed x hx]

end SmoothAlong

theorem invert [T2Space X] [Nonempty X] (d : Coordinates A) (k : IsCompact S)
    (r : ∀ z ∈ S, AtSection A f z) :
    ∃ e : OpenPartialHomeomorph (X × ℝ) (X × ℝ), SmoothAlong A S e ∧
      (e : X × ℝ → X × ℝ) = f := by
  have b : InjOn f S :=
    fun x hx y hy q => (r x hx).fixed.symm.trans (q.trans (r y hy).fixed)
  obtain ⟨L,w,l⟩ := inverse_near k b (fun x hx => (r x hx).local_inv d)
  subst f
  refine ⟨L,⟨w,fun x hx => (r x hx).fixed,fun x hx => (r x hx).smooth,?_⟩,rfl⟩
  intro x hx a m
  have y := (r x hx).fixed
  have j : x ∈ L.target := by simpa only [y] using L.map_source (w hx)
  exact (r x hx).inverse_germ m (L.continuousAt_symm j)
    (by simpa only [y] using L.left_inv (w hx)) (L.eventually_right_inverse j)

/-- Smoothness of the ambient extensions at a point of the product,
    in product coordinates. -/
def InFrame (A : Functions X) (f : X × ℝ → X × ℝ) (z : X × ℝ) : Prop :=
  ∃ a : Coordinate A, z.1 ∈ a.e.source ∧ (f z).1 ∈ a.e.source ∧
    ContDiffAt ℝ ∞ (expr a f) (frame a z)

theorem SmoothAlong.around (g : SmoothAlong A S e) (d : Coordinates A) (q : z ∈ S) :
    ∀ᶠ y in 𝓝 z, InFrame A e y := by
  obtain ⟨a,i⟩ := d z.1
  have r : z ∈ (frame a).source := ⟨i,trivial⟩
  have l : (e z).1 ∈ a.e.source := by rw [g.fixed z q]; exact i
  filter_upwards [continuousAt_fst.eventually (a.e.open_source.eventually_mem i),
    (e.continuousAt (g.mem q)).fst.eventually (a.e.open_source.eventually_mem l),
    ((frame a).continuousAt r).eventually (g.smooth z q a i)] with y hy b c
  exact ⟨a,hy,b,c⟩

end ANNS.ChapterIII.Bumping.Collar

