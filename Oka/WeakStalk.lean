module

public import Oka.CommonDenominator
public import Oka.Noetherian

/-! Finite generation over the base local ring at a fixed fibre, via the bounded-degree numerator. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

variable {n : ℕ} {p : V} {c : Fin (n+1) → V → ℂ}
variable {I : Type} [Fintype I] {G : I → V × ℂ → ℂ} {f g : V × ℂ → ℂ}

theorem finite_family {T : Type} {k : ℕ} (F : T → Fin k → HolGerm V) :
    ∃ (m : ℕ) (t : Fin m → T), ∀ x : T, ∃ a : Fin m → HolGerm V,
      ∀ i, F x i = ∑ j, a j * F (t j) i := by
  have := HolGerm.noetherian V
  obtain ⟨S,hS,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := HolGerm V) (range F)).mp
    (IsNoetherian.noetherian _)
  let e := (Fintype.equivFin S).symm
  choose t ht using fun j => hS (e j).property
  have hspan : Submodule.span (HolGerm V) (range (F ∘ t)) = Submodule.span (HolGerm V) (range F) := by
    rw [he]
    congr 1
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      rw [Function.comp_apply, ht]
      exact (e j).property
    · intro hy
      exact ⟨e.symm ⟨y,hy⟩,by simp [ht]⟩
  refine ⟨_, t, fun x => ?_⟩
  have hx : F x ∈ Submodule.span (HolGerm V) (range (F ∘ t)) := by
    rw [hspan]
    exact Submodule.subset_span (mem_range_self _)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  refine ⟨a,fun i => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using
    congrFun ha.symm i

omit [FiniteDimensional ℂ V] in
theorem realize_combination {k : ℕ} (r : Fin k → V → ℂ) (hr : ∀ i, AnalyticAt ℂ (r i) p)
    (s : I → Fin k → V → ℂ) (hs : ∀ j i, AnalyticAt ℂ (s j i) p)
    (a : I → HolGerm V)
    (he : ∀ i, germAt (r i) p (hr i) = ∑ j, a j * germAt (s j i) p (hs j i)) :
    ∃ b : I → V → ℂ, (∀ j, AnalyticAt ℂ (b j) p) ∧
      ∀ᶠ x in 𝓝 p, ∀ y, (vectorPoly r x).eval y = ∑ j, b j x * (vectorPoly (s j) x).eval y := by
  choose b hb hbe using fun j => exists_germAt_representative (a j) p
  have hh (i) : ∀ᶠ x in 𝓝 p, r i x = ∑ j, b j x * s j i x := by
    have ha (j) : AnalyticAt ℂ (fun x => b j x * s j i x) p := (hb j).mul (hs j i)
    apply (germAt_eq_iff (hr i) (analytic_sum _ (fun j x => b j x * s j i x)
      (fun j _ => ha j))).mp
    rw [germAt_sum _ _ ha,he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hbe j]
    rfl
  refine ⟨b,hb,?_⟩
  filter_upwards [Filter.eventually_all.mpr hh] with x hx y
  simp only [vectorPoly,ofFn_eq_sum_monomial,← C_mul_X_pow_eq_monomial,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,hx,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def OnFibre (c : Fin (n+1) → V → ℂ) (x : V) (A : V × ℂ → Prop) :=
  branch c x ≠ 0 → ∀ y, polynomialFamily c (x,y) = 0 → A (x,y)

def Mem (c : Fin (n+1) → V → ℂ) (G : I → V × ℂ → ℂ) (p : V) (f : V × ℂ → ℂ) :=
  ∃ a : I → V → ℂ, (∀ i, AnalyticAt ℂ (a i) p) ∧
    ∀ᶠ x in 𝓝 p, OnFibre c x (fun z => f z = ∑ i, a i x * G i z)

/-- This is a statement at one fibre. It does not yet assert generation at adjacent fibres. -/
theorem finite_stalk (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p) :
    ∃ (m : ℕ) (G : Fin m → V × ℂ → ℂ),
      (∀ i, WeakAt c (G i) p) ∧ ∀ f, WeakAt c f p → Mem c G p f := by
  obtain ⟨_,Q,_,hQ⟩ := common_denominator hn ht hc
  let T := {f : V × ℂ → ℂ // WeakAt c f p}
  choose r hr he using fun f : T => hQ f f.property
  let R := fun f i => germAt (r f i) p (hr f i)
  obtain ⟨m,t,ht'⟩ := finite_family R
  refine ⟨m,fun j => (t j).val,fun j => (t j).property,?_⟩
  intro f hf
  let u : T := ⟨f,hf⟩
  obtain ⟨a,ha⟩ := ht' u
  obtain ⟨b,hb,hbe⟩ := realize_combination (r u) (hr u) (fun j => r (t j))
    (fun j => hr _) a ha
  refine ⟨b,hb,?_⟩
  filter_upwards [he u,hbe,Filter.eventually_all.mpr (fun j => he (t j))]
    with x hx hbx htj hdx y hy
  apply mul_left_cancel₀ hdx
  change branch c x * u.val (x,y) = _
  rw [← hx hdx y hy,hbx,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm,htj j hdx y hy]
  ring

end Oka.Weak
