module

public import ANNS.ChapterIII.ToroidalDifference
public import ANNS.ChapterIII.ToroidalCousin

/-! # ANNS III.2.202. Solving the additive cocycle of changes of logarithm branch -/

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

abbrev patch (i : punctures) : Opens punctures :=
  ⟨{x | AnalyticAt ℂ (logAround i.val) x.val},
    (isOpen_analyticAt ℂ _).preimage continuous_subtypeVal⟩

theorem central (i : punctures) : i ∈ patch i := log_analytic i.property

theorem patch_cover : iSup patch = ⊤ := top_unique
  (fun x _ => Opens.mem_iSup.mpr ⟨x,central x⟩)

namespace Summand
variable (s : Summand per)

def jump (i j : punctures) (z : E) : ℂ := s.diff (logAround i.val z) (logAround j.val z)

/-- A solution of the additive Cousin problem on the logarithm patches. -/
structure Correction where
  b : punctures → E → ℂ
  hol : ∀ i (x : punctures), x ∈ patch i → AnalyticAt ℂ (b i) x.val
  eq : ∀ i j (x : punctures), x ∈ patch i → x ∈ patch j →
    b j x.val - b i x.val = s.jump i j x.val

theorem solves : Nonempty s.Correction := by
  have ha (i j x : punctures) (hi : x ∈ patch i) (hj : x ∈ patch j) :
      AnalyticAt ℂ (s.jump i j) x.val := by
    apply s.analytic_diff (u:=logAround i.val) (v:=logAround j.val) hi hj
    filter_upwards [punctures.isOpen.eventually_mem x.property] with z hz
    exact (local_exp j.property hz).trans (local_exp i.property hz).symm
  have hd (i j k x : punctures) (_ : x ∈ patch i) (_ : x ∈ patch j) (_ : x ∈ patch k) :
      s.jump j k x.val - s.jump i k x.val + s.jump i j x.val = 0 :=
    s.triangle ((local_exp j.property x.property).trans (local_exp i.property x.property).symm)
      ((local_exp k.property x.property).trans (local_exp j.property x.property).symm)
  obtain ⟨b,hb,he⟩ := split punctures_convex patch_cover s.jump ha hd
  exact ⟨b,hb,he⟩

end Summand

end ANNS.ChapterIII.Kazama.Toroidal
