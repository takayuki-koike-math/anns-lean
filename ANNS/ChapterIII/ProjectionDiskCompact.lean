module

public import ANNS.ChapterIII.RegularDiskDirection

/-! # ANNS III.2.90. Compactness of the incidence set over a disk, using properness of the finite representative from III.2.43. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

open Parametrization Oka.FiniteMap

variable {Z : Set (H n)} {π₀ : H n → H m} {W : Set (H m)}
    {d : H m → ℂ} {b : ℂ → H m} {q : ℕ}

theorem compact_over (P : ProjectionData π₀ Z W d) {B : Set (H m)}
    (hk : IsCompact B) (hs : B ⊆ W) : IsCompact (overSet π₀ Z B) := by
  have h : IsCompact ((Subtype.val : W → H m) ⁻¹' B) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hk
      (fun y hy ↦ ⟨⟨y,hs hy⟩,rfl⟩)
  have hh := ((proper_projection P.finite).isCompact_preimage h).image continuous_subtypeVal
  convert hh using 1
  ext z
  exact ⟨fun hz ↦ ⟨⟨z,hz.1,hs hz.2⟩,hz.2,rfl⟩,fun ⟨x,hx,e⟩ ↦ e ▸ ⟨x.property.1,hx⟩⟩

def incidence (π₀ : H n → H m) (Z : Set (H n)) (b : ℂ → H m) : Set (ℂ × H n) :=
  {p | ‖p.1‖ ≤ 1 ∧ p.2 ∈ Z ∧ π₀ p.2 = b p.1}

theorem incidence_compact (P : ProjectionData π₀ Z W d)
    (hb : Continuous b) (hm : ∀ z,‖z‖ ≤ 1 → b z ∈ W) :
    IsCompact (incidence π₀ Z b) := by
  let D := closedBall (0 : ℂ) 1
  let B := b '' D
  have hs : B ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    exact hm z (by simpa [D,mem_closedBall] using hz)
  have hk : IsCompact D := isCompact_closedBall _ _
  have hZ := compact_over P (hk.image hb) hs
  have hc : ContinuousOn π₀ (overSet π₀ Z B) :=
    fun z hz ↦ ((P.finite _ (hs hz.2)).hol z ⟨hz.1,rfl⟩).continuousAt.continuousWithinAt
  have he : incidence π₀ Z b =
      {p ∈ D ×ˢ overSet π₀ Z B | π₀ p.2 = b p.1} := by
    ext ⟨t,z⟩
    constructor
    · rintro ⟨ht,hz,h⟩
      have ht' : t ∈ D := mem_closedBall_zero_iff.mpr ht
      exact ⟨⟨ht',hz,show π₀ z ∈ B from ⟨t,ht',h.symm⟩⟩,h⟩
    rintro ⟨⟨ht,hz⟩,h⟩
    exact ⟨mem_closedBall_zero_iff.mp ht,hz.1,h⟩
  rw [he]
  have h' := hk.prod hZ
  exact h'.of_isClosed_subset (h'.isClosed.isClosed_eq
    (hc.comp continuous_snd.continuousOn fun _ hy ↦ hy.2) (hb.comp continuous_fst).continuousOn)
    (fun _ hy ↦ hy.1)

end ANNS.ChapterIII.Plurisubharmonic.Maximum
