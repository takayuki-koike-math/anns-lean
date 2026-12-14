module

public import ANNS.ChapterI.ProjectiveFlags

/-! # Real characteristic cells of complex projective space

The real 2k-ball is mapped to the coordinate flag by the explicit complex
characteristic disk. Its interior is exactly the last-nonzero-coordinate stratum.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped LinearAlgebra.Projectivization Classical

namespace ANNS.Projective

variable {N : ℕ}

def realCharacteristic (k : Fin N) (x : Fin (2*k.val) → ℝ) : ℙ ℂ (Fin N → ℂ) :=
  projectivePrefix k (characteristic ((Cells.complexBallModel k.val).equiv x))

theorem continuous_realCharacteristic (k : Fin N) : Continuous (realCharacteristic k) :=
  (projectivePrefix_isClosedEmbedding k).continuous.comp
    (continuous_characteristic.comp (Cells.complexBallModel k.val).equiv.continuous)

def realBallHomeomorph (k : ℕ) :
    ball (0 : Fin (2*k) → ℝ) 1 ≃ₜ ball (0 : Fin k → ℂ) 1 :=
  ((Cells.complexBallModel k).equiv.image _).trans
    (Homeomorph.setCongr (Cells.complexBallModel k).image_ball)

def realCellHomeomorph (k : Fin N) :
    ball (0 : Fin (2*k.val) → ℝ) 1 ≃ₜ stratum k :=
  (((realBallHomeomorph k.val).trans openCellHomeomorph).trans
    ((projectivePrefix_isClosedEmbedding k).isEmbedding.homeomorphImage _)).trans
      (Homeomorph.setCongr (image_projectivePrefix_chart k))

theorem realCellHomeomorph_apply (k : Fin N) (x : ball (0 : Fin (2*k.val) → ℝ) 1) :
    (realCellHomeomorph k x).val = realCharacteristic k x.val := by
  change projectivePrefix k (openCellHomeomorph (realBallHomeomorph k.val x)).val = _
  rw [openCellHomeomorph_apply]
  rfl

theorem image_realCharacteristic_ball (k : Fin N) :
    realCharacteristic k '' ball 0 1 = stratum k := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← realCellHomeomorph_apply k ⟨x,hx⟩]
    exact (realCellHomeomorph k ⟨x,hx⟩).property
  · intro hp
    obtain ⟨x,hx⟩ := (realCellHomeomorph k).surjective ⟨p,hp⟩
    exact ⟨x.val,x.property,(realCellHomeomorph_apply k x).symm.trans
      (congrArg Subtype.val hx)⟩

theorem image_realCharacteristic_closedBall (k : Fin N) :
    realCharacteristic k '' closedBall 0 1 = flag k := by
  change (projectivePrefix k ∘ characteristic ∘ (Cells.complexBallModel k.val).equiv) '' _ = _
  rw [image_comp, image_comp, (Cells.complexBallModel k.val).image_closedBall]
  have hc : characteristic '' closedBall (0 : Fin k.val → ℂ) 1 = univ := by
    ext p
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨z,hz⟩ := characteristic_closedBall_surjective p
    exact ⟨z.val,z.property,hz⟩
  rw [hc, image_univ, range_projectivePrefix]

theorem realCharacteristic_boundary (k : Fin N) (x : Fin (2*k.val) → ℝ)
    (hx : x ∈ sphere 0 1) : ∃ j : Fin N, j < k ∧ realCharacteristic k x ∈ stratum j := by
  have hz : (Cells.complexBallModel k.val).equiv x ∈ sphere 0 1 := by
    rw [← (Cells.complexBallModel k.val).image_sphere]
    exact mem_image_of_mem _ hx
  apply exists_earlier_stratum k (realCharacteristic k x)
  · exact projectivePrefix_mem_flag _ _
  · change (Projectivization.mk ℂ
      (prefixMap k (diskVector ((Cells.complexBallModel k.val).equiv x))) _).rep k = 0
    rw [rep_coordinate_zero_iff, prefixMap_last]
    have hn : ‖(Cells.complexBallModel k.val).equiv x‖ = 1 := by
      simpa only [mem_sphere_iff_norm, sub_zero] using hz
    simp [diskVector,hn]

/-- A characteristic map with the partial inverse required by mathlib's CW definition. -/
def realCell (k : Fin N) : PartialEquiv (Fin (2*k.val) → ℝ) (ℙ ℂ (Fin N → ℂ)) where
  toFun := realCharacteristic k
  invFun p := if hp : p ∈ stratum k then ((realCellHomeomorph k).symm ⟨p,hp⟩).val else 0
  source := ball 0 1
  target := stratum k
  map_source' x hx := by
    rw [← realCellHomeomorph_apply k ⟨x,hx⟩]
    exact (realCellHomeomorph k ⟨x,hx⟩).property
  map_target' p hp := by
    simp only [dite_eq_left hp]
    exact ((realCellHomeomorph k).symm ⟨p,hp⟩).property
  left_inv' x hx := by
    have he := realCellHomeomorph_apply k ⟨x,hx⟩
    have hp : realCharacteristic k x ∈ stratum k := by
      rw [← he]
      exact (realCellHomeomorph k ⟨x,hx⟩).property
    simp only [dite_eq_left hp]
    have hh : (⟨realCharacteristic k x,hp⟩ : stratum k) = realCellHomeomorph k ⟨x,hx⟩ :=
      Subtype.ext he.symm
    rw [hh, Homeomorph.symm_apply_apply]
  right_inv' p hp := by
    simp only [dite_eq_left hp]
    rw [← realCellHomeomorph_apply]
    exact congrArg Subtype.val ((realCellHomeomorph k).apply_symm_apply ⟨p,hp⟩)

theorem realCell_continuousOn_symm (k : Fin N) :
    ContinuousOn (realCell k).symm (realCell k).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun p : stratum k ↦ if hp : p.val ∈ stratum k then
    ((realCellHomeomorph k).symm ⟨p.val,hp⟩).val else 0)
  convert (continuous_subtypeVal.comp (realCellHomeomorph k).symm.continuous) using 1
  funext p
  simp only [dite_eq_left p.property, Function.comp_apply, Subtype.eta]

end ANNS.Projective
