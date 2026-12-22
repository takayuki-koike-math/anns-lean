module

public import ANNSUedaBridge.AffinePatch
public import ANNS.ChapterIII.PshAtlasMaximum

/-! # ANNS V.4.10. Holomorphic graphs with a prescribed holomorphic summand. -/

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

variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable {p : Gauge D}
namespace Patch
variable (P : Patch p)

/-- The coordinate w + g is holomorphic. We normalize it to vanish at the
chosen point; the anti-holomorphic summand in q is independent of this choice. -/
def liftGraph (y : Y) (F : X → ℂ) (t : X) : Y :=
  D.put P.i t (D.w P.i y + P.g (D.π y) - P.g t + F t)

theorem hit (hy : D.π y ∈ P.V) {F : X → ℂ} (he : F (D.π y) = 0) :
    P.liftGraph y F (D.π y) = y := by
  unfold liftGraph
  rw [he,add_zero,add_sub_cancel_right,D.recover (P.inside hy)]

theorem regular (hx : x ∈ P.V) {F : X → ℂ} (hF : A.Good F x) :
    A.RegularAt B (P.liftGraph y F) x :=
  D.lift (A.identity x)
    (((show A.Good (fun _ => D.w P.i y + P.g (D.π y)) x from analyticAt_const).subtract
      (P.lift x hx)).add hF) (P.inside hx)

theorem formula (hy : D.π y ∈ P.V) (hx : x ∈ P.V) (F : X → ℂ) :
    p.q P.i (P.liftGraph y F x) =
      p.q P.i y + F x + conj (P.f x - P.f (D.π y)) := by
  unfold q liftGraph
  rw [D.proj (P.inside hx),D.coord (P.inside hx),P.split _ hx,P.split _ hy,map_sub]
  ring

def wave (x : X) (d : ℂ) (z : X) : ℂ := d * (P.f z - P.f x)

theorem wave_good (hx : x ∈ P.V) (x₀ : X) (d : ℂ) : A.Good (P.wave x₀ d) x :=
  (show A.Good (fun _ => d) x from analyticAt_const).smul
    ((P.good _ hx).subtract (show A.Good (fun _ => P.f x₀) x from analyticAt_const))

theorem wave_zero (x : X) (d : ℂ) : P.wave x d x = 0 := by simp [wave]

/-- For a unit phase c with c q(y) = Ψ(y), prescribe the holomorphic
summand F in the rotated coordinate. -/
theorem graphs (hy : D.π y ∈ P.V) {c : ℂ} (hc : ‖c‖ = 1)
    (he : c * p.q P.i y = (p.ψ y : ℂ)) {F : X → ℂ}
    (hF : A.Good F (D.π y)) (hz : F (D.π y) = 0) :
    ∃ L : X → Y, L (D.π y) = y ∧ A.RegularAt B L (D.π y) ∧
      ∀ᶠ z in 𝓝 (D.π y), p.ψ (L z) =
        ‖(p.ψ y : ℂ) + F z + conj (P.wave (D.π y) (conj c) z)‖ := by
  have h : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];exact one_ne_zero)
  let G (t : X) := c⁻¹ * F t
  refine ⟨P.liftGraph y G,P.hit hy (by simp [G,hz]),P.regular hy
    ((show A.Good (fun _ => c⁻¹) (D.π y) from analyticAt_const).smul hF),?_⟩
  filter_upwards [P.V.isOpen.mem_nhds hy] with z ham
  have hu : D.π (P.liftGraph y G z) ∈ D.U P.i := by
    rw [liftGraph,D.proj (P.inside ham)]
    exact P.inside ham
  rw [p.local_value hu,P.formula hy ham G]
  have ht (a : ℂ) : ‖a‖ = ‖c * a‖ := by rw [norm_mul,hc,one_mul]
  rw [ht,mul_add,mul_add,he,show c * G z = F z from mul_inv_cancel_left₀ h (F z),
    wave,map_mul,starRingEnd_self_apply]

end Patch
end Gauge

end
end ANNS.ChapterV.Affine
