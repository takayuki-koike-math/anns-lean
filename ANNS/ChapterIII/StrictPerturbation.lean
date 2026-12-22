module

public import ANNS.ChapterIII.StrictMatrix

/-! # ANNS III.2.85. Perturbing a positive complex Hessian, by Mini-Exercise I.3.3(i) on the open domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Strict

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

theorem small_matrix (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hx : x ∈ U) (hp : (matrix f x).PosDef) :
    ∃ V : Set (H n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ ε : ℝ,0 < ε ∧
      ∀ t : ℝ, |t| < ε → ∀ y ∈ V,(matrix f y - t • matrix g y).PosDef := by
  have hA {a : H n → ℝ} (ha : ContDiffOn ℝ 2 a U) :
      Continuous (fun y : U ↦ matrix a y) := by
    refine continuous_iff_continuousAt.mpr (fun y ↦ ?_)
    exact (hessian_continuous (smooth_lift (ha.contDiffAt (ho.mem_nhds y.prop)))).comp
      continuous_subtypeVal.continuousAt
  have hM {a : H n → ℝ} (ha : ContDiffOn ℝ 2 a U) (y : U) : (matrix a y).IsHermitian :=
    hermitian (ha.contDiffAt (ho.mem_nhds y.prop))
  obtain ⟨S,hS,ε,hε,h⟩ := ANNS.ChapterI.mini_exercise_3_3_i
    (fun y : U ↦ matrix f y) (fun y : U ↦ matrix g y) (hA hf) (hA hg) (hM hf) (hM hg)
    (t₀ := (⟨x,hx⟩ : U)) hp
  obtain ⟨T,ht,hT,hx'⟩ := _root_.mem_nhds_iff.mp hS
  refine ⟨Subtype.val '' T,ho.isOpenMap_subtypeVal T hT,⟨⟨x,hx⟩,hx',rfl⟩,
    image_subset_iff.mpr (fun y _ ↦ y.prop),ε,hε,?_⟩
  rintro t h' _ ⟨y,hy,rfl⟩
  exact h y (ht hy) t h'

theorem smul_on (hg : ContDiffOn ℝ 2 g U) (t : ℝ) : ContDiffOn ℝ 2 (t • g) U :=
  contDiffOn_const.smul hg

theorem small_perturb (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hx : x ∈ U) (hp : (matrix f x).PosDef) :
    ∃ V : Set (H n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ ε : ℝ,0 < ε ∧
      ∀ t : ℝ, |t| < ε → Psh V (Plane.ofReal (f - t • g)) := by
  obtain ⟨V,hV,hvx,hs,ε,he,h⟩ := small_matrix ho hf hg hx hp
  refine ⟨V,hV,hvx,hs,ε,he,fun t ht ↦ ?_⟩
  have hd : ContDiffOn ℝ 2 (f - t • g) V := (hf.sub (smul_on hg t)).mono hs
  apply (proposition_2_81 hV hd).mpr
  intro y hy
  have hh := ho.mem_nhds (hs hy)
  change (matrix (f-t • g) y).PosSemidef
  rw [matrix_sub (hf.contDiffAt hh) ((smul_on hg t).contDiffAt hh),matrix_smul (hg.contDiffAt hh)]
  exact (h t ht y hy).posSemidef

end ANNS.ChapterIII.Plurisubharmonic.Strict
