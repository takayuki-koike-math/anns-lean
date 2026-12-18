module

public import ANNS.ChapterIII.StrictDefect

/-! # ANNS III.2.87. A squared defect corrects the pullback and vanishes identically on the embedded space. -/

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

variable {F : H n → H m} {G : H m → H n}

theorem StrictAt.near (hu : StrictAt u x) : ∀ᶠ y in 𝓝 x,StrictAt u y := by
  obtain ⟨V,ho,hx,ε,he,hp⟩ := hu
  exact (ho.eventually_mem hx).mono fun _ hy ↦ ⟨V,ho,hy,ε,he,hp⟩

theorem square_zero : square (0 : H n) = 0 := by simp [square,FubiniStudy.sq]

theorem square_smooth (n : ℕ) (l : ℕ∞ω) : ContDiff ℝ l (square (n := n)) := by
  exact ContDiff.sum (fun i _ ↦ (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) i))

theorem StrictAt.correct {w : H m → WithBot ℝ} (hw : StrictAt w (F x))
    (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G (F x)) :
    StrictAt (shift (w ∘ F) (square ∘ defect F G)) x := by
  obtain ⟨D,ho,hd,ε,he,hp⟩ := hw
  obtain ⟨T,ht,hT,hx⟩ := _root_.mem_nhds_iff.mp
    (hF.eventually_analyticAt.and (hF.continuousAt.eventually (ho.eventually_mem hd)))
  have hc : ContDiffAt ℝ 2 (ε • square) (F x) := contDiffAt_const.smul square_c2.contDiffAt
  have h₁ := hc.comp x (hF.contDiffAt.restrict_scalars ℝ)
  have h₂ := square_c2.contDiffAt.comp x ((defect_analytic hF hG).contDiffAt.restrict_scalars ℝ)
  refine StrictAt.of_shift hT hx ?_ (h₁.add h₂) (transverse_positive hF hG he)
  change Psh T (shift (shift (w ∘ F) (square ∘ defect F G))
    (-(((ε • square) ∘ F) + square ∘ defect F G)))
  rw [shift_twice,neg_add_rev,← add_assoc,add_neg_cancel,zero_add]
  exact proposition_2_83 hp ho hT (F := F) (fun _ hy ↦ (ht hy).1) (fun _ hy ↦ (ht hy).2)

theorem defect_zero {X : Type} [TopologicalSpace X] {j : X → H n} {p : X}
    (h : j =ᶠ[𝓝 p] (G ∘ F) ∘ j) : ∀ᶠ y in 𝓝 p,square (defect F G (j y)) = 0 := by
  filter_upwards [h] with y hy
  change square (j y - ((G ∘ F) ∘ j) y) = 0
  rw [sub_eq_zero.mpr hy,square_zero]

end ANNS.ChapterIII.Plurisubharmonic.Strict
