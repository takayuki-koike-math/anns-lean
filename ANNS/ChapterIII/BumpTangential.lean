module

public import ANNS.ChapterIII.BumpExponential

/-! # ANNS III.2.158. From the complex tangent space to strict positivity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
open Hypersurface
variable {t r : ℝ}

/-- Local eventual lower bounds for the parameter can be made uniform.
    Monotonicity is needed only on the compact set itself. -/
theorem uniform_parameter {K : Set X} (k : IsCompact K) (P : ℝ → X → Prop)
    (loc : ∀ x ∈ K, ∃ t : ℝ, 0 < t ∧ ∀ᶠ y in 𝓝[K] x, ∀ s ≥ t, P s y) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, ∀ s ≥ t, P s x := by
  refine k.induction_on (p := fun D => ∃ t : ℝ, 0 < t ∧ ∀ x ∈ D, ∀ s ≥ t, P s x)
    ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro S T i ⟨t,h,e⟩
    exact ⟨t,h,fun x a => e x (i a)⟩
  · rintro S T ⟨t,h,e⟩ ⟨s,g,l⟩
    refine ⟨max t s,h.trans_le (le_max_left _ _),?_⟩
    rintro x (a|a) u hu
    · exact e _ a _ ((le_max_left _ _).trans hu)
    exact l _ a _ ((le_max_right _ _).trans hu)
  intro x hx
  obtain ⟨t,h,e⟩ := loc x hx
  exact ⟨{y | ∀ s ≥ t, P s y},e,t,h,fun _ hy => hy⟩

def Tangential (f : H n → ℝ) (x : H n) : Prop :=
  ∀ z ∈ tangent f x, z ≠ 0 → 0 < Chain.quad f x z

theorem Tangential.amplify (h : Tangential f x) (d : ContDiffAt ℝ 2 f x) :
    ∃ t : ℝ, 0 < t ∧ StrictAt (Plane.ofReal (raise t ∘ f)) x := by
  let P (t : ℝ) (z : H n) := 0 < Chain.quad f x z + t * normalTerm f x z
  have loc (z : H n) (hz : z ∈ sphere (0 : H n) 1) :
      ∃ t : ℝ, 0 < t ∧ ∀ᶠ y in 𝓝[sphere (0 : H n) 1] z, ∀ s ≥ t, P s y := by
    have m : ∃ t : ℝ, 0 < t ∧ P t z := by
      have i := normalTerm_nonneg f x z
      rcases i.eq_or_lt with e|r
      · have a := h z ((normalTerm_zero d z).mp e.symm) (by intro u; simp [u] at hz)
        exact ⟨1,zero_lt_one,by simpa only [P,← e,mul_zero,add_zero] using a⟩
      obtain ⟨t,ht⟩ := exists_gt (max 0 (-Chain.quad f x z / normalTerm f x z))
      exact ⟨t,(le_max_left _ _).trans_lt ht,by
        have b := (div_lt_iff₀ r).mp ((le_max_right _ _).trans_lt ht)
        unfold P
        linarith⟩
    obtain ⟨t,ht,b⟩ := m
    have c : Continuous (fun u => Chain.quad f x u + t * normalTerm f x u) := by
      simp only [Chain.quad_real,sndD,normalTerm]
      fun_prop
    refine ⟨t,ht,?_⟩
    filter_upwards [(c.continuousWithinAt (x := z)).eventually (lt_mem_nhds b)] with y hy s hs
    exact lt_of_lt_of_le hy (add_le_add_right
      (mul_le_mul_of_nonneg_right hs (normalTerm_nonneg f x y)) _)
  obtain ⟨t,ht,e⟩ := uniform_parameter (isCompact_sphere (0 : H n) 1) P loc
  have a := (raise_smooth t (k := 2)).contDiffAt.comp x d
  have b : Positive (hessian (corrected (raise t ∘ f) x) x) := by
    apply positive_of_on_sphere
    intro z hz
    rw [hessian_corrected a,formula_206 d ht]
    exact mul_pos (by norm_num) (mul_pos (Real.exp_pos _) (e _ hz t le_rfl))
  refine ⟨t,ht,(Chain.strict_at a).mpr ?_⟩
  intro z hz
  have l := b _ hz
  rw [hessian_corrected a] at l
  linarith

theorem raised_mono (d : ContDiffAt ℝ 2 f x) (h : 0 < t) (i : t ≤ r)
    (p : StrictAt (Plane.ofReal (raise t ∘ f)) x) :
    StrictAt (Plane.ofReal (raise r ∘ f)) x := by
  have a := (Chain.strict_at ((raise_smooth t).contDiffAt.comp x d)).mp p
  refine (Chain.strict_at ((raise_smooth r).contDiffAt.comp x d)).mpr ?_
  intro z hz
  have u := a z hz
  rw [formula_206 d h,mul_pos_iff_of_pos_left (Real.exp_pos _)] at u
  rw [formula_206 d (h.trans_le i),mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact lt_of_lt_of_le u (add_le_add_right
    (mul_le_mul_of_nonneg_right i (normalTerm_nonneg f x z)) _)

end ANNS.ChapterIII.Bumping.Support
