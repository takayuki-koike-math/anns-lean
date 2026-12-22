module

public import ANNS.ChapterIII.ToroidalStrip

/-! # ANNS III.2.202. Continuation by a cyclic difference with no choice of fundamental representative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

variable {c : ℂ} {m n : ℤ}

def continued (a u : ℂ) (f g : E → ℂ) (c : ℂ) (n : ℤ) (x : E) : ℂ :=
  g (iterate a u n x) - sumOrbit a u f n x + n • c

include hu in
theorem continue_lt (e : ∀ z ∈ strip A,twist a u z ∈ strip A →
    g (twist a u z) - g z = f z - c)
    (h : m < n) (i : iterate a u m x ∈ strip A) (j : iterate a u n x ∈ strip A) :
    continued a u f g c m x = continued a u f g c n x := by
  have k : iterate a u (n-m) (iterate a u m x) ∈ strip A := by
    rwa [iter_comp A hu,sub_add_cancel]
  have t : n = 1 + m := sub_eq_iff_eq_add.mp (one_step A hu (sub_pos.mpr h) i k)
  rw [t,← iter_comp A hu,iter_one] at j
  have r := e _ i j
  unfold continued
  rw [t,← iter_comp A hu,iter_one,sum_add A hu,sum_one,add_smul,one_smul]
  linear_combination -r

include hu in
theorem independent (e : ∀ z ∈ strip A,twist a u z ∈ strip A →
    g (twist a u z) - g z = f z - c)
    (i : iterate a u m x ∈ strip A) (j : iterate a u n x ∈ strip A) :
    continued a u f g c m x = continued a u f g c n x := by
  rcases lt_trichotomy m n with h|rfl|h
  · exact continue_lt A hu e h i j
  · rfl
  exact (continue_lt A hu e h j i).symm

def globalSection (f g : E → ℂ) (c : ℂ) (x : E) : ℂ :=
  if h : x ∈ Ω then continued a u f g c (reaches A hu h).choose x else 0

theorem global_eq (e : ∀ z ∈ strip A,twist a u z ∈ strip A →
    g (twist a u z) - g z = f z - c)
    (hx : x ∈ Ω) (i : iterate a u n x ∈ strip A) :
    globalSection A hu f g c x = continued a u f g c n x := by
  rw [globalSection,dite_eq_left hx]
  exact independent A hu e (reaches A hu hx).choose_spec i

theorem global_analytic (h : AnalyticOnNhd ℂ f Ω) (k : AnalyticOnNhd ℂ g (strip A))
    (e : ∀ z ∈ strip A,twist a u z ∈ strip A → g (twist a u z) - g z = f z - c) :
    AnalyticOnNhd ℂ (globalSection A hu f g c) Ω := by
  intro x hx
  obtain ⟨n,hn⟩ := reaches A hu hx
  have hc : AnalyticAt ℂ (continued a u f g c n) x :=
    (((k _ hn).comp (iter_analytic n x)).sub (sum_analytic A hu h n x hx)).add analyticAt_const
  apply hc.congr
  filter_upwards [punctures.isOpen.eventually_mem hx,
    (iter_analytic n x).continuousAt.eventually ((strip_open A).eventually_mem hn)] with y hy h'
  exact (global_eq A hu e hy h').symm

include A hu in
theorem solvable (d : Bound u) : Solvable a u := by
  intro f h
  obtain ⟨g,c,k,e⟩ := solve_strip A hu d h
  refine ⟨globalSection A hu f g c,c,global_analytic A hu h k e,fun x hx => ?_⟩
  have ht : twist a u x ∈ Ω := by rw [← iter_one]; exact iter_star A hu _ hx
  obtain ⟨n,hn⟩ := reaches A hu ht
  have hn' : iterate a u (n+1) x ∈ strip A := by rwa [← iter_comp A hu,iter_one]
  rw [global_eq A hu e ht hn,global_eq A hu e hx hn']
  unfold continued
  rw [sum_add A hu,sum_one,← iter_comp A hu,iter_one,add_smul,one_smul]
  abel

end ANNS.ChapterIII.Kazama.Toroidal
