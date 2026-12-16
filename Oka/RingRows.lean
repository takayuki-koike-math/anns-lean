module

public import Oka.OnBricks

/-! Scalar coefficients on compact and open sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


def fn (c : RingOn U) := functionOfSection D U c

theorem analytic_fn (c : RingOn U) : AnalyticOnNhd ℂ (fn c) (region U) :=
  functionOfSection_analytic D U c

def ofHol (f : V → ℂ) (h : AnalyticOnNhd ℂ f (region U)) : RingOn U :=
  sectionOfAnalytic D U f h

omit [FiniteDimensional ℂ V] in
@[simp] theorem eval_ofHol {f : V → ℂ} (h : AnalyticOnNhd ℂ f (region U)) (x : U) :
    eval x (ofHol f h) = f x.val := rfl

omit [FiniteDimensional ℂ V] in
theorem eval_res (i : W ≤ U) (c : RingOn U) (x : W) :
    eval x (res i c) = eval ⟨x.val,i x.property⟩ c := rfl

omit [FiniteDimensional ℂ V] in
theorem eval_fn (i : W ≤ U) (c : RingOn U) (x : W) :
    eval x (res i c) = fn c x.val :=
  (functionOfSection_value D U c ⟨x.val,i x.property⟩).symm

omit [FiniteDimensional ℂ V] in
theorem ext {c d : RingOn U} (h : ∀ x : U, eval x c = eval x d) : c = d :=
  section_ext_value c d h

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem neighborhood {C : Set V} (h : K ⊆ region U)
    (hc : ∀ x ∈ K, C ∈ 𝓝 x) :
    ∃ W : Opens D, K ⊆ region W ∧ W ≤ U ∧ region W ⊆ C := by
  refine ⟨U ⊓ inside D C,?_,inf_le_left,(region_mono inf_le_right).trans (region_inside _ _)⟩
  rw [region_inf]
  exact subset_inter h (inside_near (h.trans (region_sub _)) hc)

omit [FiniteDimensional ℂ V] in
theorem rows_near [Fintype J] (h : K ⊆ region U) {f : J → V → ℂ} (hf : Hol K f) :
    ∃ W : Opens D, K ⊆ region W ∧ W ≤ U ∧
      ∃ b : Row J W, ∀ j (x : W), eval x (b j) = f j x.val := by
  obtain ⟨W,hw,i,he⟩ := neighborhood (C := {x | ∀ j, AnalyticAt ℂ (f j) x}) h
    (fun x hx => eventually_all.mpr (fun j => (hf j x hx).eventually_analyticAt))
  exact ⟨W,hw,i,fun j => ofHol (f j) (fun _ hx => he hx j),fun _ _ => rfl⟩

variable [Fintype I] [Fintype J]

theorem split_coeff (h : MatrixSplits A B) (ha : IsCompact A) (hb : IsCompact B)
    (hu : A ⊆ region U) (hw : B ⊆ region W) (ht : A ∩ B ⊆ region T)
    (m : J → Row I T) (n : I → Row J T) (f : Row J T) :
    ∃ P Q : Opens D, A ⊆ region P ∧ B ⊆ region Q ∧ P ≤ U ∧ Q ≤ W ∧
      ∃ l : P ⊓ Q ≤ T, ∃ (a : Row I P) (b : Row J Q)
        (w : Row I (P ⊓ Q)) (v : Row J (P ⊓ Q)),
      pull inf_le_left a = w + ∑ j, v j • pull l (m j) ∧
      pull l f + pull inf_le_right b = v + ∑ i, w i • pull l (n i) := by
  obtain ⟨G,H,w,v,hG,hH,ha',hb',he⟩ := h (fun i j => fn (m j i)) (fun j i => fn (n i j))
    (fun j => fn (f j)) (fun i j => (analytic_fn _).mono ht) (fun j i => (analytic_fn _).mono ht)
    (fun j => (analytic_fn _).mono ht)
  obtain ⟨Y,hy,iy,a,ea⟩ := rows_near hu hG
  obtain ⟨Z,hz,iz,b,eb⟩ := rows_near hw hH
  let C := {y | (∀ i, G i y = w i y + ∑ j, fn (m j i) y * v j y) ∧
      (∀ j, fn (f j) y + H j y = v j y + ∑ i, fn (n i j) y * w i y)}
  obtain ⟨X,hx,ix,ex⟩ := neighborhood (C := C) ht he
  obtain ⟨L,hl,il,c,ec⟩ := rows_near hx ha'
  obtain ⟨S,hs,is,d,ed⟩ := rows_near hl hb'
  obtain ⟨P,Q,hp,hq,i,j,k⟩ := shrink_overlap ha hb hy hz hs
  refine ⟨P,Q,hp,hq,i.trans iy,j.trans iz,k.trans (is.trans (il.trans ix)),
    pull i a,pull j b,pull (k.trans is) c,pull k d,?_,?_⟩
  · funext r
    apply ext
    intro x
    have e := (ex (region_mono (k.trans (is.trans il)) (mem_region.mpr x.property))).1 r
    simp only [pull,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,res_res,map_add,
      map_sum,map_mul]
    simp only [eval_res,ea,ec,ed]
    have hh (s : RingOn T) (z : T) : eval z s = fn s z.val := (functionOfSection_value D T s z).symm
    simp only [hh]
    simpa only [mul_comm] using e
  · funext r
    apply ext
    intro x
    have e := (ex (region_mono (k.trans (is.trans il)) (mem_region.mpr x.property))).2 r
    simp only [pull,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,res_res,map_add,
      map_sum,map_mul,eval_res,eb,ec,ed]
    have hh (s : RingOn T) (z : T) : eval z s = fn s z.val := (functionOfSection_value D T s z).symm
    simp only [hh]
    simpa only [mul_comm] using e

end Oka.Cartan.Sec
