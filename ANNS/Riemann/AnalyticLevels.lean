module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regular levels on a compact real parameter set

On each compact part of the domain of a real analytic function there are
only finitely many critical values, even when the function is constant
on some components. Away from these values each level is finite and
the derivative at every point of that level is nonzero.
-/

public section

namespace ANNS.Riemann

open Set Filter
open scoped Topology

variable {s : Set ℝ} {f : ℝ → ℝ} {c x : ℝ}

/-- On the selected subset, local equality with the value at the centre
gives a finite image by compactness of the ambient parameter set. -/
private theorem finite_image_of_local_eq (hs : IsCompact s) (g : ℝ → ℝ) (p : ℝ → Prop)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, p y → g y = g x) :
    (g '' {y ∈ s | p y}).Finite := by
  change (g '' (s ∩ {y | p y})).Finite
  refine hs.induction_on (p := fun t => (g '' (t ∩ {y | p y})).Finite) ?_ ?_ ?_ ?_
  · simp
  · intro t u htu hu
    exact hu.subset (image_mono (inter_subset_inter_left _ htu))
  · intro t u ht hu
    rw [union_inter_distrib_right, image_union]
    exact ht.union hu
  · intro x hx
    refine ⟨{y | p y → g y = g x}, mem_nhdsWithin_of_mem_nhds (h x hx), ?_⟩
    apply (finite_singleton (g x)).subset
    rintro _ ⟨y, ⟨hy, hpy⟩, rfl⟩
    exact hy hpy

/-- A level is finite if no point of the compact set has a neighbourhood
on which the function is identically equal to that level. -/
theorem finite_level_of_not_eventually_eq (hs : IsCompact s) (hf : AnalyticOnNhd ℝ f s)
    (hne : ∀ x ∈ s, ¬ ∀ᶠ y in 𝓝 x, f y = c) :
    {x ∈ s | f x = c}.Finite := by
  suffices h : (id '' {x ∈ s | f x = c}).Finite by simpa using h
  refine finite_image_of_local_eq hs id (fun y => f y = c) ?_
  intro x hx
  have hz : ∀ᶠ y in 𝓝[≠] x, f y ≠ c :=
    ((hf x hx).eventually_eq_or_eventually_ne analyticAt_const).resolve_left (hne x hx)
  rw [eventually_nhdsWithin_iff] at hz
  exact hz.mono fun y hy hfy => by_contra fun h => hy h hfy

/-- A regular level on a compact parameter set has finitely many points. -/
theorem finite_level_of_deriv_ne_zero (hs : IsCompact s) (hf : AnalyticOnNhd ℝ f s)
    (hreg : ∀ x ∈ s, f x = c → deriv f x ≠ 0) :
    {x ∈ s | f x = c}.Finite := by
  apply finite_level_of_not_eventually_eq hs hf
  intro x hx he
  have heq : f =ᶠ[𝓝 x] fun _ => c := he
  apply hreg x hx heq.eq_of_nhds
  rw [heq.deriv_eq, deriv_const]

private theorem eventually_eq_of_deriv_zero (hf : AnalyticAt ℝ f x)
    (hz : ∀ᶠ y in 𝓝 x, deriv f y = 0) : ∀ᶠ y in 𝓝 x, f y = f x := by
  let t := interior {y | AnalyticAt ℝ f y ∧ deriv f y = 0}
  have hx : x ∈ t := mem_interior_iff_mem_nhds.mpr (hf.eventually_analyticAt.and hz)
  have h : ∀ y ∈ t, AnalyticAt ℝ f y ∧ deriv f y = 0 := fun _ hy => interior_subset hy
  have hdiff : DifferentiableOn ℝ f t := fun y hy =>
    (h y hy).1.differentiableAt.differentiableWithinAt
  have hzero : EqOn (deriv f) 0 t := fun {y} hy => (h y hy).2
  have hopen := isOpen_interior.isOpen_inter_preimage_of_deriv_eq_zero hdiff hzero {f x}
  exact mem_of_superset (hopen.mem_nhds (show x ∈ t ∩ f ⁻¹' {f x} from ⟨hx, rfl⟩))
    fun _ hy => hy.2

/-- There are finitely many critical values on any compact set where
the function is real analytic. Local constancy contributes just one value
in each neighbourhood on which the derivative vanishes. -/
theorem finite_critical_values (hs : IsCompact s) (hf : AnalyticOnNhd ℝ f s) :
    (f '' {x ∈ s | deriv f x = 0}).Finite := by
  refine finite_image_of_local_eq hs f (fun y => deriv f y = 0) ?_
  intro x hx
  rcases (hf x hx).deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · exact (eventually_eq_of_deriv_zero (hf x hx) hz).mono fun _ hy _ => hy
  · rw [eventually_nhdsWithin_iff] at hz
    refine hz.mono fun y hy hdy => ?_
    exact congrArg f (by_contra fun h => hy h hdy)

/-- Where the analytic germ is nowhere constant, even the critical points
are finite on compact sets. -/
theorem finite_critical_points_of_not_locally_constant (hs : IsCompact s)
    (hf : AnalyticOnNhd ℝ f s) (hne : ∀ x ∈ s, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    {x ∈ s | deriv f x = 0}.Finite :=
  finite_level_of_not_eventually_eq hs hf.deriv fun x hx hz =>
    hne x hx (eventually_eq_of_deriv_zero (hf x hx) hz)

/-- On a compact interval, two distinct function values suffice to exclude
a locally constant analytic germ anywhere in the interval. -/
theorem finite_critical_points_of_nonconstant (hs : IsCompact s) (hc : IsPreconnected s)
    (hf : AnalyticOnNhd ℝ f s) (hne : ∃ a ∈ s, ∃ b ∈ s, f a ≠ f b) :
    {x ∈ s | deriv f x = 0}.Finite := by
  refine finite_critical_points_of_not_locally_constant hs hf ?_
  intro x hx he
  have h : EqOn f (fun _ => f x) s :=
    hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx he
  obtain ⟨a, ha, b, hb, hab⟩ := hne
  exact hab ((h ha).trans (h hb).symm)

/-- Outside finitely many exceptional values every level is finite and regular.
No connectedness assumption is needed on the compact parameter set. -/
theorem exists_finite_exceptional_levels (hs : IsCompact s) (hf : AnalyticOnNhd ℝ f s) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ c ∉ bad,
      {x ∈ s | f x = c}.Finite ∧ ∀ x ∈ s, f x = c → deriv f x ≠ 0 := by
  refine ⟨_, finite_critical_values hs hf, ?_⟩
  intro c hc
  have hreg : ∀ x ∈ s, f x = c → deriv f x ≠ 0 :=
    fun x hx he hz => hc ⟨x, ⟨hx, hz⟩, he⟩
  exact ⟨finite_level_of_deriv_ne_zero hs hf hreg, hreg⟩

end ANNS.Riemann
