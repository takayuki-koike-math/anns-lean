module

public import Oka.NormalizeCompact

/-! The values of a frame separate branches and every finite value is a linear combination of the frame values. -/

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
variable {J : Type} [Fintype J] {G : I → X → ℂ}

theorem Frame.evaluate (h : Frame A G p) (t : Weak A p f) :
    ∃ c : I → ℂ, ∀ z : Branch A, z.base = p → z.val f = ∑ i, c i * z.val (G i) := by
  obtain ⟨a,ha,e⟩ := h.span f t
  refine ⟨fun i => a i p,fun z hz => ?_⟩
  subst p
  rw [z.eval_congr t e]
  have k := fun i => (ha i).weak.mul (h.weak i)
  refine (z.eval_sum Finset.univ (fun i => a i * G i) (fun i _ => k i)).trans ?_
  exact Finset.sum_congr rfl (fun i _ => by
    rw [z.eval_mul (ha i).weak (h.weak i),z.eval_hol (ha i)])

theorem Frame.separates (h : Frame A G p) (hw : w.base = p) (hz : z.base = p)
    (e : ∀ i, w.val (G i) = z.val (G i)) : w = z := by
  subst p
  apply w.ext hz.symm
  intro f hf
  obtain ⟨c,t⟩ := h.evaluate hf
  rw [t _ rfl,t _ hz]
  exact Finset.sum_congr rfl (fun i _ => by rw [e])

theorem distinguish (a : Atlas A) (hw : w.base = p) (hz : z.base = p) (e : w ≠ z) :
    ∃ f, Weak A p f ∧ w.val f = 1 ∧ z.val f = 0 := by
  subst p
  obtain ⟨f,hf,d⟩ : ∃ f, Weak A w.base f ∧ w.val f ≠ z.val f := by
    by_contra! t
    exact e (w.ext hz.symm t)
  let c := z.val f
  let k := (w.val f - c)⁻¹
  have s := hol_const (p := w.base) a c
  have t := hol_const (p := w.base) a k
  refine ⟨_,(hf.sub s.weak).mul t.weak,?_,?_⟩
  · rw [w.eval_mul (hf.sub s.weak) t.weak,w.eval_sub hf s.weak,w.eval_hol s,w.eval_hol t]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr d)
  · rw [← hz] at hf s t
    rw [z.eval_mul (hf.sub s.weak) t.weak,z.eval_sub hf s.weak,z.eval_hol s,show c = z.val f from rfl,
      sub_self,zero_mul]
end Oka.Grauert.Normalize
