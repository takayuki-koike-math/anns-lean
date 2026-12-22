module

public import ANNSUedaBridge.AffineSigns

/-! # ANNS V.4.10. The common smooth reference function Φ and its sublevel control. -/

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

open Plurisubharmonic Plurisubharmonic.Strict Calculus
open scoped ComplexOrder
variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y} {f g : Y → ℝ}

namespace Gauge
variable (p : Gauge D)

def Φ (y : Y) := Real.sqrt (1 + p.ψ y ^ 2)

theorem lower (y : Y) : p.ψ y ≤ p.Φ y := by
  unfold Φ
  exact (Real.le_sqrt (p.nonneg _) (by positivity)).mpr (by linarith)

theorem upper_phi (y : Y) : p.Φ y ≤ p.ψ y + 1 := by
  unfold Φ
  have h := p.nonneg y
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)

theorem local_phi {i : J} (hy : D.π y ∈ D.U i) :
    p.Φ =ᶠ[𝓝 y] root (sq 1 (p.q i)) := by
  filter_upwards [p.local_eq hy] with z hz
  unfold Φ root Calculus.sq UedaLevi.modulus
  rw [hz]

theorem smooth_q {i : J} (hy : D.π y ∈ D.U i) :
    ContDiffAt ℝ ∞ (p.q i ∘ (B.chart y).e.symm) ((B.chart y).e y) := by
  have hu : B.PluriharmonicOn (p.q i) (D.π ⁻¹' (D.U i : Set X)) := fun _ h => p.pluri h
  exact hu.smooth ((D.U i).isOpen.preimage D.reg.continuous)
    (B.admits_chart y) (B.mem y) hy

theorem mild (y : Y) : Mild B p.Φ y := by
  obtain ⟨i,hi⟩ := D.covers (D.π y)
  refine Mild.congr (f := root (sq 1 (p.q i))) ?_ (p.local_phi hi).symm
  have h : Pluriharmonic.At (p.q i ∘ (B.chart y).e.symm) ((B.chart y).e y) := p.pluri hi
  exact ⟨root_smooth (sq_smooth (p.smooth_q hi) 1) (one_pos.trans_le (sq_pos _ _)),
    root_nonneg h⟩

end Gauge

end
end ANNS.ChapterV.Affine
