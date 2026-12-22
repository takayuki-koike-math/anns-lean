module

public import ANNS.ChapterIII.KazamaAnnuli

/-! # ANNS III.2.200. A punctured-disc Laurent splitting with an entire tail, and the shrinking equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
open ANNS.AnnularCauchy
variable {f : ℂ → ℂ} {C r R s : ℝ}

theorem head_stable (hf : Punctured R f) (p : 0 < r) (h : r < R)
    (q : 0 < s) (j : s < R) :
    EqOn (AnnularCauchy.inner r R f) (AnnularCauchy.inner s R f) (ball 0 R) := by
  rcases le_total r s with w|w
  · exact (coherent_parts hf p w j).1.symm
  exact (coherent_parts hf q w h).1

def head (R : ℝ) (f : ℂ → ℂ) := AnnularCauchy.inner (R/2) R f

theorem head_diff (hR : 0 < R) (hf : Punctured R f) :
    DifferentiableOn ℂ (head R f) (ball 0 R) :=
  inner_holomorphic (half_pos hR) (half_lt_self hR) (on_annulus hf (half_pos hR))

theorem punctured_split (hR : 0 < R) (hf : Punctured R f) (hz : z ≠ 0) (w : ‖z‖ < R) :
    f z = head R f z + tail hR f z⁻¹ := by
  obtain ⟨a,p,h⟩ := exists_between (norm_pos_iff.mpr hz)
  have j := h.trans w
  rw [head,head_stable hf (half_pos hR) (half_lt_self hR) p j (mem_ball_zero_iff.mpr w),
    tail_agrees hR hf p j (inv_mem_disc p h)]
  exact (AnnularCauchy.split p j (on_annulus hf p) ⟨h,w⟩).symm

theorem punctured_solution (d : Bound u) (hu : ‖u‖ = 1)
    (hR : 0 < R) (hf : Punctured R f) :
    ∃ (s : ℝ) (b : ℂ → ℂ), 0 < s ∧ s < R ∧ Punctured s b ∧
      ∀ z : ℂ,z ≠ 0 → ‖z‖ < s → b (u*z) - b z = f z - head R f 0 := by
  obtain ⟨t,p,q,a,e⟩ := disc_solution d hu hR (head_diff hR hf)
  obtain ⟨g,j⟩ := entire_solution (inverse_bound hu d) (by rw [norm_inv,hu,inv_one]) (tail_entire hR hf)
  refine ⟨t,fun z => solution u (head R f) z + solution u⁻¹ (tail hR f) z⁻¹,p,q,?_,?_⟩
  · exact fun z hz l => (a z (mem_ball_zero_iff.mpr l)).add ((g _).comp (analyticAt_id.inv hz))
  intro z hz w
  dsimp only
  rw [punctured_split hR hf hz (w.trans q),mul_inv,add_sub_add_comm,e z (mem_ball_zero_iff.mpr w),
    j,tail_zero]
  ring

/-- No nonzero constant is a coboundary, even after shrinking. -/
theorem constant_obstruction {c : ℂ} (hR : 0 < R) (hf : Punctured R f)
    (hu : ‖u‖ = 1) (e : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → f (u*z) - f z = c) : c = 0 := by
  let g := head R f
  let l := tail hR f
  let G := fun z => g (u*z) - g z
  let L := fun z => l (u⁻¹*z) - l z
  have a : DifferentiableOn ℂ G (ball 0 R) := by
    have b := head_diff hR hf
    refine (b.comp ((differentiableOn_const u).mul differentiableOn_id) ?_).sub b
    intro z hz
    change u*z ∈ ball (0:ℂ) R
    simpa only [mem_ball_zero_iff,norm_mul,hu,one_mul] using hz
  have k := tail_entire hR hf
  have b : Entire L := fun z => ((k _).comp (analyticAt_const.mul analyticAt_id)).sub (k z)
  have r := half_pos hR
  have j := half_lt_self hR
  have t := SphereDifference.unique_normalization (f:=fun _ => c) (g:=G) (h:=L) r j
    (differentiableOn_const c) a (fun z _ => (b z).differentiableAt.differentiableWithinAt)
    (by simp [L]) (by
      intro z hz
      have h := norm_pos_iff.mp (r.trans hz.1)
      have w := e z h hz.2
      rw [punctured_split hR hf (mul_ne_zero (nonzero hu) h) (by rw [norm_mul,hu,one_mul];exact hz.2),
        punctured_split hR hf h hz.2,mul_inv,add_sub_add_comm] at w
      exact w)
  have m := SphereDifference.unique_normalization (f:=fun _ => c) (g:=fun _ => c) (h:=fun _ => 0)
    r j (differentiableOn_const c) (differentiableOn_const c) (differentiableOn_const 0) rfl (by simp)
  have v := (m.1 (mem_ball_self hR)).symm.trans (t.1 (mem_ball_self hR))
  simpa only [G,mul_zero,sub_self] using v

end ANNS.ChapterIII.Kazama


