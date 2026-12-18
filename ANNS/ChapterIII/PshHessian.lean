module

public import ANNS.ChapterIII.AffineLeviTrace

/-! # ANNS III.2.81. The pointwise Hessian and semipositive form criteria for C² functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace ComplexTangent Levi Hypersurface Jet
open scoped Laplacian ComplexOrder ComplexConjugate

variable {n m : ℕ} {U : Set (H n)} {V : Set (H m)} {f : H n → ℝ} {a v x : H n} {z : ℂ}

theorem slice_smooth (hf : ContDiffOn ℝ 2 f U) (a v : H n) :
    ContDiffOn ℝ 2 (f ∘ line a v) (line a v ⁻¹' U) :=
  hf.comp (fun z _ ↦ (line_real a v z).contDiffWithinAt) (fun _ h ↦ h)

theorem hermitian (hf : ContDiffAt ℝ 2 f x) : (hessian (lift f) x).IsHermitian :=
  hessian_real (smooth_lift hf) (Eventually.of_forall (lift_real f))

theorem psh_lines (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    Psh U (Plane.ofReal f) ↔
      ∀ x ∈ U, ∀ v, 0 ≤ OneOne.h (hessian (lift f) x) v v := by
  constructor
  · intro hp x hx v
    by_cases hv : v = 0
    · simp [hv,OneOne.h_matrix]
    have ht : line x v 0 ∈ U := by rwa [line_zero]
    have hs := (Plane.criterion (ho.preimage (line_cont x v)) (slice_smooth hf x v)).mp
      (hp.slice x v hv) 0 ht
    have he := (positive_line (hf.contDiffAt (ho.mem_nhds ht))).mp hs
    rwa [line_zero] at he
  intro hp
  refine ⟨Plane.upper_iff.mpr hf.continuousOn.upperSemicontinuousOn,fun a v _ ↦ ?_⟩
  apply (Plane.criterion (ho.preimage (line_cont a v)) (slice_smooth hf a v)).mpr
  exact fun z hz ↦ (positive_line (hf.contDiffAt (ho.mem_nhds hz))).mpr (hp _ hz v)

theorem proposition_2_81 (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    Psh U (Plane.ofReal f) ↔ ∀ x ∈ U, (hessian (lift f) x).PosSemidef := by
  rw [psh_lines ho hf]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦
    OneOne.lines_iff_posSemidef (hermitian (hf.contDiffAt (ho.mem_nhds hx)))

theorem proposition_2_81_form (hn : 1 ≤ n) (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    Psh U (Plane.ofReal f) ↔ ∀ x ∈ U,
      Positivity.WeaklyPositive (Positivity.split hn) OneOne.singleRow (hessian (lift f) x) := by
  rw [proposition_2_81 ho hf]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦
    (OneOne.lemma_1_7_iii hn (hermitian (hf.contDiffAt (ho.mem_nhds hx)))).symm

end ANNS.ChapterIII.Plurisubharmonic
