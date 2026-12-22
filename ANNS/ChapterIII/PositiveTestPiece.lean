module

public import ANNS.ChapterIII.StrongRowCoordinates
public import ANNS.ChapterIII.RowPositiveCurrent

/-! # ANNS III.2.103. Compact scalar weights and coordinate windows for positive tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open Plurisubharmonic.Representation Set TopologicalSpace Filter
open scoped Manifold Topology ContDiff

variable {Ω : Opens (H n)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : H n → E} {ε : ℝ}

theorem test_piece (φ : RTest Ω) (d : H n → ℝ) (hd : ContDiffOn ℝ ∞ d Ω) :
    ∃ ψ : RTest Ω,∀ z,ψ z = φ z * d z := by
  have hm : tsupport (fun z ↦ φ z * d z) ⊆ tsupport φ := by
    apply closure_mono
    exact fun _ hz ↦ left_ne_zero_of_mul hz
  refine ⟨⟨_,contDiff_iff_contDiffAt.mpr ?_,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hm,hm.trans φ.tsupport_subset⟩,
    fun _ ↦ rfl⟩
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact φ.contDiff.contDiffAt.mul (hd.contDiffAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hz)))
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
  exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _

def Coordinates.increment (b : Coordinates D) (F : H n → E)
    (ε : ℝ) (x : H n) (i : b.Index) (y : H n) :=
  ε + b.coeff i (F y) - b.coeff i (F x)

theorem Coordinates.increment_smooth (b : Coordinates D) (hF : ContDiffOn ℝ ∞ F Ω)
    (ε : ℝ) (x : H n) (i : b.Index) :
    ContDiffOn ℝ ∞ (b.increment F ε x i) Ω :=
  (contDiffOn_const.add ((b.coeff i).contDiff.comp_contDiffOn hF)).sub contDiffOn_const

theorem Coordinates.window (b : Coordinates D) (hF : ContDiffOn ℝ ∞ F Ω)
    (hε : 0 < ε) (x : Ω) :
    ∃ V : Set (H n), IsOpen V ∧ x.val ∈ V ∧ ∀ y ∈ V,∀ i,0 ≤ b.increment F ε x.val i y := by
  have he : ∀ᶠ y in 𝓝 x.val,∀ i,0 ≤ b.increment F ε x.val i y := by
    apply eventually_all.mpr
    intro i
    have hc := (b.increment_smooth hF ε x.val i).continuousOn.continuousAt
      (Ω.isOpen.mem_nhds x.property)
    exact (hc.eventually (lt_mem_nhds (show 0 < b.increment F ε x.val i x.val by
      simpa only [increment,add_sub_cancel_right] using hε))).mono fun _ h ↦ h.le
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp he
  exact ⟨V,ho,hx,fun _ h ↦ hV h⟩

end ANNS.ChapterIII.Bidegree.Frame
