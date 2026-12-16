module

public import Oka.RingRows
public import Oka.Hadamard

/-! A local coefficient modulo the ideal of a point is constant on a compact brick after division. -/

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


variable (e : V ≃L[ℂ] (I → ℂ)) (p : V)

def coords (D : Opens V) : Row I (⊤ : Opens D) :=
  fun i => ofHol (coord e p i) (fun x _ => coord_hol e p i x)

def constSec (D : Opens V) (a : ℂ) : RingOn (⊤ : Opens D) :=
  ofHol (fun _ => a) analyticOnNhd_const

omit [FiniteDimensional ℂ V] in
theorem eval_coords (i : I) (x : U) :
    eval x (res le_top (coords e p D i)) = coord e p i x.val := rfl

omit [FiniteDimensional ℂ V] in
theorem eval_const (a : ℂ) (x : U) :
    eval x (res le_top (constSec D a)) = a := rfl

variable [Fintype I]

theorem local_coords (c : RingOn U) (x : V) (hx : x ∈ region U) :
    ∃ b : I → V → ℂ, (∀ i, AnalyticAt ℂ (b i) x) ∧
      ∀ᶠ y in 𝓝 x, fn c y - fn c p = ∑ i, b i y * coord e p i y := by
  by_cases h : x = p
  · subst x
    obtain ⟨b,hb,he⟩ := hadamard e (analytic_fn c _ hx)
    exact ⟨b,hb,Eventually.of_forall he⟩
  obtain ⟨i,hi⟩ : ∃ i, coord e p i x ≠ 0 := by
    by_contra! hn
    exact h (sub_eq_zero.mp (e.injective (by rw [map_zero]; exact funext hn)))
  let a := fun y => (fn c y - fn c p) / coord e p i y
  have ha : AnalyticAt ℂ a x := ((analytic_fn c _ hx).sub analyticAt_const).div
    (coord_hol _ _ _ _) hi
  refine ⟨fun j y => if i = j then a y else 0,?_,?_⟩
  · intro j
    by_cases h' : i = j
    · simp only [h',ite_true]; exact ha
    · simp only [h',ite_false]; exact analyticAt_const
  · filter_upwards [(coord_hol e p i x).continuousAt.eventually_ne hi] with y hy
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,a,div_mul_cancel₀ _ hy]

theorem coord_rep (h : Lifts D K) (hu : K ⊆ region U) (c : RingOn U) :
    ∃ W : Opens D, K ⊆ region W ∧ ∃ i : W ≤ U, ∃ b : Row I W,
      res i c = res le_top (constSec D (fn c p)) + ∑ l, res le_top (coords e p D l) * b l := by
  let g : I → Vec (unit D) Unit U := fun l _ => res (le_top (a := U)) (coords e p D l)
  let s : Vec (unit D) Unit U := fun _ => c - res (le_top (a := U)) (constSec D (fn c p))
  have he : Represented g s K := by
    apply h (structureSheaf_coherent D) hu
    intro x hx
    obtain ⟨b,hb,hb'⟩ := local_coords e p c x (hu hx)
    let C := {y | (∀ i, AnalyticAt ℂ (b i) y) ∧ fn c y - fn c p = ∑ i, b i y * coord e p i y}
    obtain ⟨W,hw,i,hw'⟩ := neighborhood (C := C) (singleton_subset_iff.mpr (hu hx)) (by
      rintro _ rfl
      exact (eventually_all.mpr (fun l => (hb l).eventually_analyticAt)).and hb')
    let a : Row I W := fun l => ofHol (b l) (fun _ hy => (hw' hy).1 l)
    refine ⟨W,hw,i,a,?_⟩
    funext u
    rw [combine_apply]
    change ∑ l, a l * res i (res le_top (coords e p D l)) =
      res i (c - res le_top (constSec D (fn c p)))
    apply ext
    intro y
    rw [map_sub,res_res,map_sub,eval_fn i c,eval_const,map_sum]
    simp only [res_res,map_mul,eval_coords]
    exact (hw' (mem_region.mpr y.property)).2.symm
  obtain ⟨W,hw,i,b,hb⟩ := he
  refine ⟨W,hw,i,b,?_⟩
  have hh := (combine_apply (cutRows i g) b ()).symm.trans (congrFun hb ())
  change ∑ l, b l * res i (res le_top (coords e p D l)) =
    res i (c - res le_top (constSec D (fn c p))) at hh
  simp only [res_res,map_sub] at hh
  rw [add_comm,← sub_eq_iff_eq_add,← hh]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem row_rep [Fintype J] (h : Lifts D K) (hu : K ⊆ region U) (c : Row J U) :
    ∃ W : Opens D, K ⊆ region W ∧ ∃ i : W ≤ U, ∃ (a : Row J (⊤ : Opens D)) (b : I → Row J W),
      pull i c = pull le_top a + ∑ l, res (le_top (a := W)) (coords e p D l) • b l := by
  let P := fun j {W : Opens D} (i : W ≤ U) (b : Row I W) =>
    res i (c j) = res le_top (constSec D (fn (c j) p)) + ∑ l, res le_top (coords e p D l) * b l
  have hr : ∀ {T W : Opens D} (j : W ≤ T) (k : T ≤ U) l b, P l k b → ∃ d, P l (j.trans k) d := by
    intro T W j k l b hb
    have he := congrArg (res j) hb
    refine ⟨pull j b,?_⟩
    simpa only [P,pull,res_res,map_add,map_sum,map_mul] using he
  obtain ⟨W,hw,i,b,hb⟩ := many hu (C := Row I) P hr (fun l => coord_rep e p h hu (c l))
  refine ⟨W,hw,i,fun l => constSec D (fn (c l) p),fun r j => b j r,?_⟩
  funext j
  simp only [pull,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact hb j

end Oka.Cartan.Sec
