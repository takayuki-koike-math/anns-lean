module

public import Oka.Slice

/-! Compact convex products in a system of complex coordinates and their separating cuts. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


structure Axes (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  idx : Type
  l : idx → V →L[ℂ] ℂ
  e : idx → V
  self : ∀ i, l i (e i) = 1
  other : ∀ i j, i ≠ j → l i (e j) = 0
  sep : ∀ {x y}, (∀ i, l i x = l i y) → x = y

def Axes.mix (R : Axes V) (i : R.idx) (x y : V) := x + (R.l i y - R.l i x) • R.e i

structure Brick (R : Axes V) (K : Set V) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  mix : ∀ i, ∀ x ∈ K, ∀ y ∈ K, R.mix i x y ∈ K

variable {K A B : Set V} {R : Axes V}

theorem Brick.inter (h : Brick R A) (k : Brick R B) : Brick R (A ∩ B) :=
  ⟨h.compact.inter_right k.compact.isClosed,h.convex.inter k.convex,
    fun i x hx y hy => ⟨h.mix i x hx.1 y hy.1,k.mix i x hx.2 y hy.2⟩⟩

namespace Axes
variable (R) (i : R.idx) (α c : ℂ)

def level (x : V) := α * R.l i x - c

theorem level_hol (p : V) : AnalyticAt ℂ (R.level i α c) p :=
  (analyticAt_const.mul ((R.l i).analyticAt p)).sub analyticAt_const

theorem coord_mix (j : R.idx) (x y : V) :
    R.l i (R.mix j x y) = if i = j then R.l i y else R.l i x := by
  by_cases h : i = j
  · subst j
    simp [mix,R.self,add_sub_cancel]
  · simp [mix,R.other i j h,h]

theorem level_mix (j : R.idx) (x y : V) :
    R.level i α c (R.mix j x y) = if i = j then R.level i α c y else R.level i α c x := by
  unfold level
  rw [R.coord_mix]
  split <;> rfl

theorem shift_eq (h : α ≠ 0) (x y : V) :
    shifted (α⁻¹ • R.e i) (R.level i α c) x (R.level i α c y) = R.mix i x y := by
  unfold shifted level mix
  rw [sub_sub_sub_cancel_right,← mul_sub,smul_smul,mul_comm α,
    mul_assoc,mul_inv_cancel₀ h,mul_one]

theorem separate {x y : V} (h : x ≠ y) :
    ∃ (j : R.idx) (u v : ℂ), u ≠ 0 ∧ (R.level j u v x).im < 0 ∧ 0 < (R.level j u v y).im := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt R.sep h)
  let u := I / (R.l j y - R.l j x)
  have hn := sub_ne_zero.mpr (Ne.symm hj)
  refine ⟨j,u,u * R.l j x + I / 2,div_ne_zero I_ne_zero hn,?_,?_⟩
  · simp [level]
  · unfold level
    rw [← sub_sub,← mul_sub,show u * (R.l j y - R.l j x) = I from div_mul_cancel₀ _ hn]
    norm_num

end Axes

namespace Brick
variable (h : Brick R K)
include h

theorem half (i : R.idx) (α c : ℂ) :
    Brick R (above K (R.level i α c)) ∧ Brick R (below K (R.level i α c)) := by
  let z := R.level i α c
  have hc : Continuous (fun x => (z x).im) :=
    continuous_im.comp (continuous_iff_continuousAt.mpr fun p => (R.level_hol i α c p).continuousAt)
  let L : V →L[ℝ] ℝ := imCLM.comp ((α • R.l i).restrictScalars ℝ)
  have he : ∀ x, (z x).im = L x - c.im := fun x => sub_im _ _
  constructor
  · refine ⟨h.compact.inter_right (isClosed_le continuous_const hc),?_,?_⟩
    · have e : above K z = K ∩ {x | c.im ≤ L x} := by
        ext x; simp only [above,mem_inter_iff,mem_ofPred_eq,he,sub_nonneg]
      rw [e]
      exact h.convex.inter (convex_halfSpace_ge L.isLinear c.im)
    · intro j x hx y hy
      exact ⟨h.mix j x hx.1 y hy.1,by rw [R.level_mix]; split; exact hy.2; exact hx.2⟩
  · refine ⟨h.compact.inter_right (isClosed_le hc continuous_const),?_,?_⟩
    · have e : below K z = K ∩ {x | L x ≤ c.im} := by
        ext x; simp only [below,mem_inter_iff,mem_ofPred_eq,he,sub_nonpos]
      rw [e]
      exact h.convex.inter (convex_halfSpace_le L.isLinear c.im)
    · intro j x hx y hy
      exact ⟨h.mix j x hx.1 y hy.1,by rw [R.level_mix]; split; exact hy.2; exact hx.2⟩

theorem bisect [FiniteDimensional ℂ V] (hn : ¬ K.Subsingleton) :
    ∃ A B, Brick R A ∧ Brick R B ∧ A ⊂ K ∧ B ⊂ K ∧ A ∪ B = K ∧ Splits A B := by
  obtain ⟨x,hx,y,hy,hxy⟩ := not_subsingleton_iff.mp hn
  obtain ⟨i,u,v,hu,hx',hy'⟩ := R.separate hxy
  let z := R.level i u v
  obtain ⟨ha,hb⟩ := h.half i u v
  refine ⟨_,_,ha,hb,⟨fun _ h => h.1,fun k => hx'.not_ge (k hx).2⟩,
    ⟨fun _ h => h.1,fun k => hy'.not_ge (k hy).2⟩,?_,?_⟩
  · ext p
    exact ⟨fun h' => h'.elim And.left And.left,fun hp =>
      (le_total 0 (z p).im).imp (And.intro hp) (And.intro hp)⟩
  · have hf : Brick R (cut K z) := by rw [← cut_eq]; exact ha.inter hb
    apply split_slice (e := u⁻¹ • R.e i) h.compact (R.level_hol i u v) hf.convex
    intro p hp q hq
    rw [R.shift_eq i u v hu]
    exact ⟨h.mix i p hp q hq.1,by rw [R.level_mix,ite_eq_left rfl]; exact hq.2⟩

end Brick

end Oka.Cartan
