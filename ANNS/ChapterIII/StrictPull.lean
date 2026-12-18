module

public import ANNS.ChapterIII.StrictHessian
public import ANNS.ChapterIII.PshHolomorphicPull

/-! # ANNS III.2.85. Holomorphic immersions pull back strict plurisubharmonic germs, including poles. -/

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

theorem StrictAt.add (hu : StrictAt u x) (hw : Psh V w) (hv : IsOpen V) (hx : x ∈ V) :
    StrictAt (w+u) x := by
  obtain ⟨D,ho,hd,ε,he,hp⟩ := hu
  refine ⟨V ∩ D,hv.inter ho,⟨hx,hd⟩,ε,he,?_⟩
  rw [shift,add_assoc]
  exact (hw.mono inter_subset_left).add (hp.mono inter_subset_right) (hv.inter ho)

theorem StrictAt.of_shift (hv : IsOpen V) (hx : x ∈ V) (hp : Psh V (shift u (-f)))
    (hf : ContDiffAt ℝ 2 f x) (hpos : (matrix f x).PosDef) : StrictAt u x := by
  have h : StrictAt (shift (shift u (-f)) f) x :=
    ((strict_iff_at hf).mpr hpos).add hp hv hx
  rwa [shift_cancel] at h

theorem StrictAt.pull {F : H m → H n} {z : H m} (hu : StrictAt u (F z))
    (hf : AnalyticAt ℂ F z) (hi : Function.Injective (fderiv ℂ F z)) :
    StrictAt (u ∘ F) z := by
  obtain ⟨D,ho,hd,ε,he,hp⟩ := hu
  obtain ⟨T,ht,hT,hz⟩ := _root_.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hf.continuousAt.eventually (ho.eventually_mem hd)))
  have hε : ContDiffAt ℝ 2 (ε • square) (F z) := contDiffAt_const.smul square_c2.contDiffAt
  have h : ContDiffAt ℝ 2 ((ε • square) ∘ F) z :=
    hε.comp z (hf.contDiffAt.restrict_scalars ℝ)
  apply StrictAt.of_shift (f := (ε • square) ∘ F) hT hz _ h
  · rw [positive_directions h]
    intro w hw
    rw [matrix,pull_levi hε hf]
    have hl : (matrix (ε • square) (F z)).PosDef := by
      rw [matrix_smul square_c2.contDiffAt]
      exact (square_positive _).smul he
    exact h_positive hl _ (fun h ↦ hw (hi (h.trans (map_zero _).symm)))
  · exact proposition_2_83 hp ho hT (F := F) (fun _ hy ↦ (ht hy).1) (fun _ hy ↦ (ht hy).2)

end ANNS.ChapterIII.Plurisubharmonic.Strict
