module

public import ANNS.ChapterI.TorusSmoothSaddle

/-! # I.8.11. The four actual attachment stages in the Appendix -/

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

def origin : Box := (⟨0,by norm_num⟩,⟨0,by norm_num⟩)

theorem rectangle_centers {c k : ℝ} (hc : 1 < c) (hk : k < 1) (hck : c < 3*k) (hk' : 0 < k) :
    coords (bottom origin) = (-3,0,0) ∧ coords (saddle₁ origin) = (-1,0,0) ∧
    coords (saddle₂ hc hk hck hk' origin) = (1,0,0) ∧
    reflect (fromCap (0,0)) = (3,0,0) := by
  have he (p : Pairs) : coords p = wrap (p.1.val,p.2.val) := rfl
  simp only [he]
  norm_num [wrap,bottom,origin,saddle₁,saddle₂,half,entry,rev,piece,seg,arc,
    reflect,fromCap,rebuild]

/-- The four stages at one regular value in each chamber. The two gluing
quotients and the last cap are the actual height sublevels and the torus.
Use baseDisk and baseCylinder for the changes of the preceding handle model. -/
theorem decomposition :
    Nonempty (closedLevel (-2) ≃ₜ Box) ∧
    IsQuotientMap firstHandle.glue ∧
    Nonempty (closedLevel 0 ≃ₜ Edge × circle) ∧
    IsQuotientMap (secondHandle (c := 2) (k := 4/5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).glue ∧
    IsQuotientMap (lastHandle (c := 2) (by norm_num)).glue := by
  let : CompactSpace (planar (3-2)) := isCompact_iff_compactSpace.mp (compact_planar _)
  let : CompactSpace torus := chartProduct.compactSpace
  let : CompactSpace (closedLevel 2) := by
    apply isCompact_iff_compactSpace.mp
    exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace torus)).inter_right
      (isClosed_le continuous_fst continuous_const)
  exact ⟨⟨baseDisk (by norm_num) (by norm_num)⟩,firstHandle.glue_quotient,
    ⟨baseCylinder (by norm_num) (by norm_num)⟩,
    (secondHandle (c := 2) (k := 4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).glue_quotient,
    (lastHandle (c := 2) (by norm_num)).glue_quotient⟩

theorem last_attaches_all {c : ℝ} (hc : 1 < c) (x : closedLevel c) :
    x.val ∈ range (lid c) ↔ x.val.1 = c :=
  ⟨(lastHandle hc).boundary_mem x,fun he ↦ (lid_range hc _).mpr ⟨x.property.1,he.ge⟩⟩

theorem zero_handle_charts {a : ℝ} (ha : a < -1) (x : closedLevel a) :
    fromCap (toCap x.val) = x.val ∧ ContDiffAt ℝ ∞ toCap x.val ∧
      ContDiffAt ℝ ∞ fromCap (toCap x.val) := by
  have hh : x.val ∈ cap := ⟨x.property.1,x.property.2.trans_lt ha⟩
  exact ⟨cap_left hh,smooth_toCap hh,smooth_fromCap (by
    rw [cap_norm hh]; linarith [x.property.2])⟩

theorem regular_interior_all {c : ℝ} (h : c < -3 ∨ (-3 < c ∧ c < -1) ∨
    (-1 < c ∧ c < 1) ∨ (1 < c ∧ c < 3) ∨ 3 < c) :
    Nonempty (ContinuousMap.HomotopyEquiv (openLevel c) (closedLevel c)) := by
  refine ⟨regularInterior c ?_⟩
  rcases h with h|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|h <;>
    unfold regularHeight <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

end ANNS.TorusHeight.Attach
