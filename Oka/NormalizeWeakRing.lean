module

public import Oka.NormalizeWeak

/-! Elementary operations on bounded holomorphic representatives on the regular locus. -/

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

theorem Weak.add (h : Weak A p f) (k : Weak A p g) : Weak A p (f + g) := by
  obtain ⟨C,hC,t⟩ := h
  obtain ⟨D,hD,s⟩ := k
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [t,s] with y hy e hr
  exact ⟨(hy hr).1.add (e hr).1,
    (norm_add_le _ _).trans (add_le_add (hy hr).2 (e hr).2)⟩

theorem Weak.mul (h : Weak A p f) (k : Weak A p g) : Weak A p (f * g) := by
  obtain ⟨C,hC,t⟩ := h
  obtain ⟨D,hD,s⟩ := k
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [t,s] with y hy e hr
  exact ⟨(hy hr).1.mul (e hr).1,
    (norm_mul_le _ _).trans (mul_le_mul (hy hr).2 (e hr).2 (norm_nonneg _) hC)⟩

theorem Weak.neg (h : Weak A p f) : Weak A p (-f) := by
  obtain ⟨C,hC,t⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [t] with y hy hr
  exact ⟨(hy hr).1.neg,by rw [Pi.neg_apply,norm_neg]; exact (hy hr).2⟩

theorem Weak.sub (h : Weak A p f) (k : Weak A p g) : Weak A p (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem weak_sum {ι : Type} (s : Finset ι) (F : ι → X → ℂ)
    (h : ∀ i ∈ s, Weak A p (F i)) : Weak A p (fun y => ∑ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hol_zero.weak
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weak_prod {ι : Type} (s : Finset ι) (F : ι → X → ℂ)
    (h : ∀ i ∈ s, Weak A p (F i)) : Weak A p (fun y => ∏ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact hol_one.weak
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Oka.Grauert.Normalize
