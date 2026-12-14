module

public import ANNS.ChapterI.SurfaceDisk

/-! # I.7.7 · the boundary word is a quotient map onto the one-skeleton
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Rose
open Cylinder Cylinder.Space
variable {E X : Type*} [TopologicalSpace E]

def Runs (p q : I → X) : Prop := ∃ f : C(I,I), q = p ∘ f

theorem Runs.refl (p : I → X) : Runs p p := ⟨ContinuousMap.id I,rfl⟩

theorem Runs.trans {p q r : I → X} (h : Runs p q) (k : Runs q r) : Runs p r := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨f.comp g,rfl⟩

theorem Runs.hit {p q : I → X} (h : Runs p q) (t : I) : q t ∈ range p := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨f t,rfl⟩

theorem Runs.op {p q : I → X} (h : Runs p q) {s : Set X}
    (hs : IsOpen (p ⁻¹' s)) : IsOpen (q ⁻¹' s) := by
  obtain ⟨f,rfl⟩ := h
  exact hs.preimage f.continuous

variable [TopologicalSpace X] {a b c : X} (p : Path a b) (q : Path b c)

theorem first_half : Runs (p.trans q) p := by
  let f : C(I,I) := ⟨fun t ↦ ⟨t/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩
  refine ⟨f,funext fun t ↦ ?_⟩
  rw [comp_apply,Path.trans_apply,dite_eq_left (show (f t : ℝ) ≤ 1/2 by
    change (t : ℝ) / 2 ≤ 1 / 2; linarith [t.property.2])]
  apply congrArg p
  exact Subtype.ext (show (t : ℝ) = 2*(t/2) by ring)

theorem second_half : Runs (p.trans q) q := by
  let f : C(I,I) := ⟨fun t ↦ ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
    by fun_prop⟩
  refine ⟨f,funext fun t ↦ ?_⟩
  rw [comp_apply,Path.trans_apply]
  split_ifs with h
  · change (1+(t:ℝ))/2 ≤ 1/2 at h
    have he : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.property.1])
    subst t
    rw [q.source]
    exact (congrArg p (Subtype.ext (show 2*((1+(↑(0 : I):ℝ))/2) = ↑(1 : I) by norm_num))).trans
      p.target |>.symm
  · apply congrArg q
    exact Subtype.ext (show (t : ℝ) = 2*((1+(t:ℝ))/2)-1 by ring)

theorem edge_in_loop (e : E) (k : Bool) : Runs (loop e) (ray (start E) (finish E) (e,k)) := by
  cases k
  · exact first_half _ _
  · apply (second_half (arc e false) (arc e true).symm).trans
    refine ⟨⟨σ,by fun_prop⟩,?_⟩
    funext t
    change arc e true t = (arc e true).symm (σ t)
    rw [Path.symm_apply,comp_apply,symm_symm]

theorem runs_letter {e : E} {l : Word E} (h : (e,false) ∈ l) : Runs (spell l) (loop e) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    rw [spell]
    by_cases he : l = []
    · subst l
      simp only [List.mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simpa using (Runs.refl (loop e))
    simp only [he,ite_false]
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact first_half _ _
    · exact (second_half _ _).trans (ih h)

theorem quotient_of_traversal [DiscreteTopology E] {l : Word E}
    (hl : ∀ i,(i,false) ∈ l) : IsQuotientMap (spell l) := by
  have H (i : E) (k : Bool) := (runs_letter (hl i)).trans (edge_in_loop i k)
  refine ⟨isCoinducing_iff.mpr ?_,?_⟩
  · intro s
    refine ⟨fun h ↦ op.mpr ⟨⟨isOpen_discrete _,isOpen_discrete _⟩,?_⟩,
      fun h ↦ h.preimage (spell l).continuous⟩
    apply isOpen_iff_continuous_mem.mpr
    apply continuous_prod_of_discrete_left.mpr
    rintro ⟨i,k⟩
    exact isOpen_iff_continuous_mem.mp ((H i k).op h)
  · intro y
    cases y with
    | base x => cases x; exact ⟨0,(spell l).source⟩
    | tip i => exact ((H i false).hit 1).elim fun t ht ↦ ⟨t,ht.trans (ray_one _)⟩
    | band a t h k =>
      obtain ⟨i,b⟩ := a
      obtain ⟨r,hr⟩ := (H i b).hit t
      exact ⟨r,hr.trans (ray_band _ _ h k)⟩

end Rose

namespace Surface

theorem quotient_boundary (g : ℕ) : IsQuotientMap (Rose.spell (boundary g)) := by
  apply Rose.quotient_of_traversal
  rintro ⟨i,b⟩
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩
  cases b <;> simp [block]

end Surface

end ANNS.AlgebraicTopology.Cell
