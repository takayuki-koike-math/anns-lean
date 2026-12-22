module

public import ANNS.ChapterIII.ToroidalLocalPrimitives

/-! # ANNS III.2.202. An entire simultaneous primitive for the first two translations -/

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

namespace Summand
variable {s : Summand per} (b : s.Correction)

def Correction.formula (i : punctures) (x : E) : ℂ :=
  b.b i (expPair x) + s.diff (logAround i.val (expPair x)) x

def Correction.H (x : E) : ℂ := b.formula (downstairs x) x

theorem Correction.on_patch (i : punctures) (hx : downstairs x ∈ patch i) :
    b.H x = b.formula i x := by
  let j : punctures := downstairs x
  have d : b.b j (expPair x) - b.b i (expPair x) =
      s.diff (logAround i.val (expPair x)) (logAround j.val (expPair x)) :=
    b.eq i j j hx (central j)
  have h := s.triangle
    ((local_exp j.property (exp_mem x)).trans (local_exp i.property (exp_mem x)).symm)
    (local_exp j.property (exp_mem x)).symm
  change b.formula j x = b.formula i x
  unfold formula
  linear_combination d + h

theorem Correction.entire (x : E) : AnalyticAt ℂ b.H x := by
  let i : punctures := downstairs x
  have h : AnalyticAt ℂ (logAround i.val ∘ expPair) x :=
    (log_analytic (exp_mem x)).comp (exp_analytic x)
  have hd := s.analytic_diff h analyticAt_id
    (Eventually.of_forall (fun z => (local_exp i.property (exp_mem z)).symm))
  have e : AnalyticAt ℂ (b.formula i) x :=
    ((show AnalyticAt ℂ (b.b i) (expPair x) from b.hol i i (central i)).comp (exp_analytic x)).add hd
  apply e.congr
  filter_upwards [exp_quotient.continuous.continuousAt.eventually
    ((patch i).isOpen.eventually_mem (show downstairs x ∈ patch i from central i))] with z hz
  exact (b.on_patch i hz).symm

theorem Correction.translate (k : Index) (x : E) :
    b.H (x + per k) - b.H x = s.value k x := by
  let i : punctures := downstairs x
  have hx : downstairs (x + per k) = i := Subtype.ext (exp_per _ _)
  have h := s.triangle (local_exp i.property (exp_mem x)).symm (exp_per x k)
  rw [s.diff_shift] at h
  rw [b.on_patch i (by rw [hx]; exact central i),b.on_patch i (central i)]
  unfold formula
  rw [exp_per]
  linear_combination -h

theorem primitive (w : Summand per) :
    ∃ H : E → ℂ, (∀ x, AnalyticAt ℂ H x) ∧ ∀ k x,H (x + per k) - H x = w.value k x :=
  let ⟨d⟩ := w.solves
  ⟨d.H,d.entire,d.translate⟩

end Summand

end ANNS.ChapterIII.Kazama.Toroidal
