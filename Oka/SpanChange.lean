module

public import Oka.RingRows
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Changing generators by a matrix which is invertible at one point. -/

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

variable [Fintype J] [Fintype L]
variable {P : Sys M I Y} {a : U ≤ Y} {b : W ≤ Y}
variable {g : J → Vec M I U} {h : L → Vec M I W} {p : D} {s t : Vec M I T}

omit [FiniteDimensional ℂ V] in
theorem Spans.replace (hg : Spans P a g) (f : L → Vec M I U)
    (hf : ∀ l, P.ok a (f l))
    (he : ∀ j, ∃ c, combine f c = g j) : Spans P a f := by
  choose c hc using he
  refine ⟨hf,?_⟩
  intro W i t ht p hp
  obtain ⟨T,k,hk,d,e⟩ := hg.2 i t ht p hp
  refine ⟨T,k,hk,∑ j, d j • pull (k.trans i) (c j),?_⟩
  rw [combine_comp]
  have he' : (fun j => combine (cutRows (k.trans i) f) (pull (k.trans i) (c j))) =
      cutRows (k.trans i) g := by
    funext j
    rw [← rest_combine,hc]
    rfl
  rwa [he']

omit [FiniteDimensional ℂ V] in
theorem combine_mem (g : J → Vec M I U) (s : Vec M I U) :
    s ∈ Submodule.span (RingOn U) (range g) ↔ ∃ c, combine g c = s :=
  Submodule.mem_span_range_iff_exists_fun (RingOn U)

omit [FiniteDimensional ℂ V] in
theorem Spans.enlarge (hg : Spans P a g) (f : L → Vec M I U)
    (hf : ∀ l, P.ok a (f l)) (he : ∀ j, ∃ l, f l = g j) : Spans P a f := by
  apply hg.replace f hf
  intro j
  obtain ⟨l,hl⟩ := he j
  exact ⟨Pi.single l 1,(combine_single _ _).trans hl⟩

theorem unit_near (hx : p ∈ U) {c : RingOn U} (hc : eval ⟨p,hx⟩ c ≠ 0) :
    ∃ W : Opens D, ∃ i : W ≤ U, p ∈ W ∧ IsUnit (res i c) := by
  have hp := mem_region.mpr hx
  have hne : fn c p ≠ 0 := by
    rw [show fn c p = _ from functionOfSection_value D U c ⟨p,hx⟩]
    exact hc
  obtain ⟨W,hw,i,he⟩ := neighborhood (C := {x | fn c x ≠ 0}) (singleton_subset_iff.mpr hp)
    (by rintro _ rfl; exact (analytic_fn c _ hp).continuousAt.eventually_ne hne)
  let b := ofHol (U := W) (fun x => (fn c x)⁻¹) (fun _ hy =>
    (analytic_fn c _ (region_mono i hy)).inv (he hy))
  refine ⟨W,i,mem_region.mp (hw (mem_singleton _)),isUnit_iff_exists_inv.mpr ⟨b,?_⟩⟩
  apply ext
  intro x
  rw [map_mul,eval_fn,map_one]
  exact mul_inv_cancel₀ (he (mem_region.mpr x.property))

omit [FiniteDimensional ℂ V] in
theorem Spans.matrix (hg : Spans P a g) {f : J → Vec M I U}
    (hf : ∀ j, P.ok a (f j)) (m : Matrix J J (RingOn U)) (hm : IsUnit m.det)
    (he : ∀ j, combine g (m j) = f j) : Spans P a f := by
  apply hg.replace _ hf
  intro j
  refine ⟨m⁻¹ j,?_⟩
  have hd : ∑ k, m⁻¹ j k • m k = (Pi.single j 1 : Row J U) := by
    funext i
    have e := congrArg (fun A : Matrix J J (RingOn U) => A j i) (m.nonsing_inv_mul hm)
    simp only [Matrix.mul_apply,Matrix.one_apply] at e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,e,eq_comm]
  have h := congrArg (combine g) hd
  rw [combine_comp,combine_single] at h
  simpa only [he] using h

theorem Spans.changed (hg : Spans P a g) {f : J → Vec M I U}
    (hf : ∀ j, P.ok a (f j)) (m : J → Row J U)
    (he : ∀ j, combine g (m j) = f j) (hp : p ∈ U)
    (hm : ∀ j k, eval ⟨p,hp⟩ (m j k) = if j = k then 1 else 0) :
    ∃ W : Opens D, ∃ i : W ≤ U, p ∈ W ∧ Spans P (i.trans a) (cutRows i f) := by
  let B : Matrix J J (RingOn U) := Matrix.of m
  have hb : (eval ⟨p,hp⟩).mapMatrix B = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hm i j
  have hu : eval ⟨p,hp⟩ B.det ≠ 0 := by rw [RingHom.map_det,hb,Matrix.det_one]; exact one_ne_zero
  obtain ⟨W,i,hw,h⟩ := unit_near hp hu
  rw [RingHom.map_det] at h
  refine ⟨W,i,hw,(hg.restrict i).matrix (fun j => P.restrict (hf j) i) _ h ?_⟩
  intro j
  have h' := congrArg (rest M i) (he j)
  rw [rest_combine] at h'
  exact h'

end Oka.Cartan.Sec
