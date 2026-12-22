module

public import ANNSUedaBridge.AffineGauge
public import ANNS.ChapterIII.PshSliceSupport
public import ANNS.ChapterIII.PshAtlasSigns
public import ANNS.ChapterIII.RemovablePshAlgebra

/-! # ANNS V.4.10. Supporting pluriharmonic functions through the zero graph. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Plurisubharmonic

theorem norm_support (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨conj z / (‖z‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg
      (norm_nonneg _),div_self hz]
  rw [div_mul_eq_mul_div,Complex.conj_mul',pow_two,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz)]

/-- In all dimensions the norm of a complex pluriharmonic function is psh,
even where the norm is not smooth. The unit phase gives a touching minorant. -/
theorem norm_psh {f : Y → ℂ} {U : Set Y} (ho : IsOpen U)
    (hf : B.PluriharmonicOn f U) : B.PshOn (Plane.ofReal fun y => ‖f y‖) U := by
  intro y hy
  let a := B.chart y
  refine ⟨coordsOn a U,open_coords a ho,mem_coords (B.mem y) hy,?_⟩
  have hc : ContinuousOn f U := fun t ht => (hf _ ht).continuousAt.continuousWithinAt
  have ht : MapsTo a.e.symm (coordsOn a U) U := fun _ h => h.2
  have hv := hc.norm.comp (a.e.continuousOn_symm.mono (show coordsOn a U ⊆ a.e.target
    from fun _ h => h.1)) ht
  apply of_slice_support (open_coords a ho) (Plane.upper_iff.mpr hv.upperSemicontinuousOn)
  intro x hx v _
  obtain ⟨c,hc',he⟩ := norm_support (f (a.e.symm x))
  have hp : B.PshOn (Plane.ofReal fun t => (c * f t).re) U :=
    ((lemma_2_84 ho).mp (fun t ht => (pluri_parts.mp ((hf t ht).smul c)).1)).1
  refine ⟨_,open_coords a ho,hx,_,psh_coords (B.admits_chart y) hp,?_,?_⟩
  · change ((c * f (a.e.symm x)).re : WithBot ℝ) = ↑‖f (a.e.symm x)‖
    rw [he,Complex.ofReal_re]
  intro w _
  apply WithBot.coe_le_coe.mpr
  exact (Complex.re_le_norm _).trans (by rw [norm_mul,hc',one_mul]; exact le_rfl)


variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable (p : Gauge D)

theorem psh : B.PshOn (Plane.ofReal p.ψ) univ := by
  intro y _
  obtain ⟨i,hi⟩ := D.covers (D.π y)
  have ho := (D.U i).isOpen.preimage D.reg.continuous
  have hp := norm_psh (B := B) (f := p.q i) ho (fun _ ht => p.pluri ht)
  exact hp.congr ho (fun _ ht => congrArg (fun u : ℝ => (u : WithBot ℝ))
    (p.local_value (i := i) ht).symm) y hi

end Gauge

end
end ANNS.ChapterV.Affine
