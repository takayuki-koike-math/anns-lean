module

public import ANNS.ChapterIII.PshHessian
public import ANNS.ChapterIII.PluriharmonicLinear
public import ANNS.ChapterIII.PolarDensities

/-! # ANNS III.2.84. The two-sign criterion for real C² functions via polarization. -/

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

open OneOne Bidegree.MeasureCoefficients

theorem neg_form (hf : ContDiffAt ℝ 2 f x) (w : H n) :
    h (hessian (lift (-f)) x) w w = -h (hessian (lift f) x) w w := by
  have e : lift (-f) = (-1:ℂ) • lift f := by funext y; simp [lift]
  have hm := smooth_lift hf
  rw [← levi_matrix (smooth_lift (ρ := -f) hf.neg),e,Pluriharmonic.scale_levi (-1) hm,
    neg_one_mul,levi_matrix hm]

theorem hessian_zero_iff (A : Mat n) : A = 0 ↔ ∀ w, h A w w = 0 := by
  constructor
  · rintro rfl w
    simp [h_matrix]
  intro he
  ext j k
  rw [← polar_value A j k]
  simp [Bidegree.MeasureCoefficients.polar,value_eq_h,he]

theorem smooth_signs (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    Pluriharmonic.On U (lift f) ↔ Psh U (Plane.ofReal f) ∧ Psh U (Plane.ofReal (-f)) := by
  rw [psh_lines ho hf,psh_lines (f := -f) ho hf.neg]
  have hh (x) (hx : x ∈ U) := neg_form (hf.contDiffAt (ho.mem_nhds hx))
  constructor
  · intro hu
    have he (x) (hx : x ∈ U) := (hessian_zero_iff _).mp (Pluriharmonic.at_iff.mp (hu _ hx)).2
    exact ⟨fun x hx w ↦ (he x hx w).ge,fun x hx w ↦ by rw [hh x hx,he x hx w,neg_zero]⟩
  rintro ⟨hp,hm⟩ x hx
  refine Pluriharmonic.at_iff.mpr ⟨smooth_lift (hf.contDiffAt (ho.mem_nhds hx)),
    (hessian_zero_iff _).mpr ?_⟩
  intro w
  have ht := hm x hx w
  rw [hh x hx,neg_nonneg] at ht
  exact le_antisymm ht (hp x hx w)

end ANNS.ChapterIII.Plurisubharmonic
