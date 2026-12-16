module

public import Oka.WeakAlgebra
public import Oka.FiniteFibres

/-! Uniform relations between weak functions by clearing one common denominator. -/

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

omit [FiniteDimensional ℂ V] in
theorem finite_cover (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p) :
    FiniteAt Prod.fst (hypersurface c) p := by
  constructor
  · apply ((finite_roots ht p).image (fun y => (p,y))).subset
    rintro ⟨x,y⟩ ⟨hz,rfl⟩
    exact ⟨y,hz,rfl⟩
  · intro F hf
    have h := all_roots_near hc ht (B := F) (fun y hy => hf (p,y) ⟨hy,rfl⟩)
    filter_upwards [h] with x hx
    rintro ⟨u,y⟩ ⟨hz,rfl⟩
    exact hx _ hz
  · rintro ⟨x,y⟩ ⟨_,rfl⟩
    exact ⟨1,fun _ => polynomialFamily c,fun _ => polynomialFamily_analytic c _ hc,
      by simp [hypersurface]⟩
  · exact fun _ _ => analyticAt_fst

def Test (c : Fin (n+1) → V → ℂ) (G : I → V × ℂ → ℂ) (x : V) (v : I → ℂ) :=
  OnFibre c x (fun z => ∑ i, G i z * v i = 0)

/-- The extra factor of the branch equation makes the test identically zero on
bad fibres, even if it contains both simple and multiple roots. -/
theorem relations (hn : 0 < n) (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p) (hG : ∀ i, WeakAt c (G i) p) :
    Restricts p (Test c G) := by
  obtain ⟨hd,Q,hQ,he⟩ := common_denominator hn ht hc
  choose r hr hre using fun i => he _ (hG i)
  let F := fun i (z : V × ℂ) => branch c z.1 * (Q z * (vectorPoly (r i) z.1).eval z.2)
  apply restrict_congr ((finite_cover ht hc).relations F ?_)
  · filter_upwards [Filter.eventually_all.mpr hre] with x hx v
    have eq (hb : branch c x ≠ 0) (y : ℂ) (hy : polynomialFamily c (x,y) = 0) :
        LinearTest F (x,y) v ↔ ∑ i, G i (x,y) * v i = 0 := by
      have e (i) := hx i hb y hy
      simp only [LinearTest,F,e,mul_assoc,← Finset.mul_sum,mul_eq_zero,or_iff_right hb]
    constructor
    · intro h hb y hy
      exact (eq hb y hy).mp (h (x,y) hy rfl)
    · rintro h ⟨x,y⟩ hz rfl
      by_cases hb : branch c x = 0
      · simp [LinearTest,F,hb]
      exact (eq hb y hz).mpr (h hb y hz)
  · rintro ⟨x,y⟩ ⟨_,rfl⟩ i
    exact ⟨F i,(hd.comp_of_eq analyticAt_fst rfl).mul
      ((hQ y).mul (vector_analytic _ (hr i) y)),Eventually.of_forall fun _ _ => rfl⟩

/-- The common denominator sends the entire weak module into this fixed span
at every nearby point, even before finite generation of the weak sheaf is known. -/
theorem denominator_mem (hn : 0 < n) (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p) (hG : ∀ f, WeakAt c f p → Mem c G p f) :
    ∀ᶠ q in 𝓝 p, ∀ f, WeakAt c f q → Mem c G q (pull (branch c) * f) := by
  obtain ⟨Q,hQ⟩ := bezout hn hc
  let u := fun z : V × ℂ => (Q.map (atPoint p z.1)).eval z.2
  let F := fun i : Fin n => fun z : V × ℂ => u z * z.2 ^ i.val
  have hF (i) : Mem c G p (F i) := hG _ (weak_of_fibre ht hc (fun y _ =>
    (mapped_analytic Q y).mul (analyticAt_snd.pow _)))
  filter_upwards [Filter.eventually_all.mpr (fun i => (hF i).near),
    Filter.eventually_all.mpr (fun i => (hc i).eventually_analyticAt)] with q hq hqc f hf
  apply mem_combine hq
  obtain ⟨r,hr,he⟩ := derivative_denominator hn ht hqc (branch_analytic hqc)
    (Eventually.of_forall fun _ => id) hf
  refine ⟨r,hr,?_⟩
  filter_upwards [he] with x hx hb y hy
  have h : branch c x * f (x,y) = u (x,y) * (vectorPoly r x).eval y := by
    rw [hx hb y hy,← hQ x y hy]
    change _ = (Q.map (atPoint p x)).eval y * _
    ring
  change branch c x * f (x,y) = _
  rw [h]
  simp only [F, vectorPoly, ofFn_eq_sum_monomial,← C_mul_X_pow_eq_monomial,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Oka.Weak
