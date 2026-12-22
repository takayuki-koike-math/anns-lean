module

public import ANNS.ChapterIII.FiberRadialDomain
public import Mathlib.Analysis.Complex.OpenMapping

/-! # ANNS III.2.205. The image of the fibre domain by the power map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}
open Kazama Kazama.Suspension
variable {A D : Opens ℂ} {s : ℝ} {b : Bool}
variable {m : ℕ}

theorem power_open (hm : 0 < m) : IsOpenMap (fun z : ℂ => z^m) := by
  have h : AnalyticOnNhd ℂ (fun z : ℂ => z^m) univ := fun _ _ => analyticAt_id.pow _
  rcases h.is_constant_or_isOpenMap with ⟨c,hc⟩|e
  · have d := (hc 0).trans (hc 1).symm
    rw [zero_pow hm.ne',one_pow] at d
    exact (zero_ne_one d).elim
  exact e

def powerImage (A : Opens ℂ) (hm : 0 < m) : Opens ℂ :=
  ⟨(fun w => w^m) '' (A : Set ℂ),power_open hm _ A.isOpen⟩

theorem power_mem (hm : 0 < m) (hw : w ∈ A) : w^m ∈ powerImage A hm :=
  ⟨w,hw,rfl⟩

theorem Radial.power_mem_iff (h : Radial A) (hm : 0 < m) :
    w^m ∈ powerImage A hm ↔ w ∈ A := by
  refine ⟨?_,power_mem hm⟩
  rintro ⟨v,hv,e⟩
  change v^m = w^m at e
  by_cases hz : w = 0
  · have d : v = 0 := eq_zero_of_pow_eq_zero (by rw [e,hz,zero_pow hm.ne'])
    rwa [hz,← d]
  exact h.shrink hv hz ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hm.ne').mp
    (by rw [← norm_pow,← norm_pow,e]))

theorem power_plane (hm : 0 < m) : powerImage ⊤ hm = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hm
  exact power_mem hm (A := ⊤) trivial

theorem power_star (hm : 0 < m) : powerImage starPlane hm = starPlane := by
  ext z
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hm
  change w^m ∈ powerImage starPlane hm ↔ w^m ∈ starPlane
  rw [punctured.power_mem_iff,star_mem,star_mem]
  exact ⟨fun hw => pow_ne_zero _ hw,fun e hw => e (by rw [hw,zero_pow hm.ne'])⟩

theorem power_disk (hm : 0 < m) (b : Bool) (hr : 0 < r) :
    powerImage (disc b r) hm = disc b (r^m) := by
  ext z
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hm
  change w^m ∈ powerImage (disc b r) hm ↔ w^m ∈ disc b (r^m)
  rw [(disk b hr).power_mem_iff,mem_disc,mem_disc,norm_pow,
    pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne']
  exact and_congr_right fun _ => forall_congr' fun _ =>
    ⟨fun hw => pow_ne_zero _ hw,fun e hw => e (by rw [hw,zero_pow hm.ne'])⟩

end ANNS.ChapterIII.FiberExpansion.Laurent

