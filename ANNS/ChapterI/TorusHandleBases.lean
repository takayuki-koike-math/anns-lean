module

public import ANNS.ChapterI.TorusFirstHandle
public import Mathlib.Analysis.Convex.GaugeRescale

/-! # I.8.11. Relating the base pieces to the preceding regular levels -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight.Attach

open Real CircleHeight Topology
open scoped ContDiff

theorem convex_planar (a : ℝ) : Convex ℝ (planar a) := by
  intro x hx y hy u v hu hv huv
  change x.1^2+x.2^2 ≤ a at hx
  change y.1^2+y.2^2 ≤ a at hy
  change (u*x.1+v*y.1)^2+(u*x.2+v*y.2)^2 ≤ a
  calc
    _ = u*(x.1^2+x.2^2) + v*(y.1^2+y.2^2) -
          u*v*((x.1-y.1)^2+(x.2-y.2)^2) := by rw [show v=1-u by linarith]; ring
    _ ≤ u*a + v*a := sub_le_self _ (by positivity) |>.trans
      (add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv))
    _ = a := by rw [← add_mul,huv,one_mul]

theorem closed_planar (a : ℝ) : IsClosed (planar a) :=
  isClosed_le (by fun_prop : Continuous fun x : ℝ × ℝ ↦ x.1^2+x.2^2) continuous_const

theorem compact_planar (a : ℝ) : IsCompact (planar a) := by
  have hs : planar a ⊆ (Icc (-√a) √a) ×ˢ (Icc (-√a) √a) := by
    intro p hp
    change p.1^2+p.2^2 ≤ a at hp
    have ha : 0 ≤ a := le_trans (by positivity) hp
    have hh : ∀ x : ℝ, x^2 ≤ a → x ∈ Icc (-√a) √a := by
      intro x hx
      have hs := sqrt_nonneg a
      have he := sq_sqrt ha
      constructor <;> nlinarith
    exact ⟨hh _ (by linarith [sq_nonneg p.2]),hh _ (by linarith [sq_nonneg p.1])⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (closed_planar a) hs

theorem planar_box {a : ℝ} (ha : 0 < a) :
    Nonempty (planar a ≃ₜ Box) := by
  let Q := (Icc (-1:ℝ) 1) ×ˢ (Icc (-1:ℝ) 1)
  have hp : (interior (planar a)).Nonempty := by
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hh : Continuous fun p : ℝ × ℝ ↦ p.1^2+p.2^2 := by fun_prop
    exact Filter.mem_of_superset (hh.continuousAt (gt_mem_nhds
      (show (0 : ℝ × ℝ).1^2 + (0 : ℝ × ℝ).2^2 < a by simpa using ha)))
      (fun _ hx ↦ le_of_lt hx)
  have hq : (interior Q).Nonempty := by
    have hi : Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
    exact ⟨0,mem_interior_iff_mem_nhds.mpr (prod_mem_nhds hi hi)⟩
  have hq' : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨f,_,hf,_⟩ := exists_homeomorph_image_eq (convex_planar a) hp
    ((compact_planar a).isVonNBounded ℝ) ((convex_Icc _ _).prod (convex_Icc _ _)) hq
    (hq'.isVonNBounded ℝ)
  rw [(closed_planar a).closure_eq,hq'.isClosed.closure_eq] at hf
  exact ⟨((f.image _).trans (Homeomorph.setCongr hf)).trans (Homeomorph.Set.prod _ _)⟩

/-- The base of the first attachment has the type of every first regular sublevel. -/
def baseDisk {a : ℝ} (lo : -3 < a) (hi : a < -1) : closedLevel a ≃ₜ Box :=
  (capDisk a hi).trans (planar_box (a:=a+3) (by linarith)).some

/-- The base of the second attachment has the type of the whole middle chamber. -/
def baseCylinder {a : ℝ} (lo : -1 < a) (hi : a < 1) : closedLevel a ≃ₜ Edge × circle :=
  (annulus a lo hi).trans ((Homeomorph.prodComm _ _).trans
    ((Homeomorph.refl _).prodCongr turnHomeo.symm))

end ANNS.TorusHeight.Attach
