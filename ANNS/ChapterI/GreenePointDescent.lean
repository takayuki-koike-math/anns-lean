module

public import ANNS.ChapterI.GreeneLeadingPower
public import ANNS.ChapterI.GreenePointPower

/-! # A first derivative cannot factor through a second order elliptic germ
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open ContDiffMapSupportedIn
variable {n : ℕ} {D K : Compacts (Chart n)} {x v : Chart n} {i : Fin n}
    {T : SmoothSupported.Space D →L[ℝ] ℝ}
variable {U : Set (Chart n)} {f : Chart n → ℝ} {P : Divergence n}

namespace Divergence

def GermDerivative (P : Divergence n) (x v : Chart n) (T : SmoothSupported.Space D →L[ℝ] ℝ) :
    Prop :=
  ∀ (b : SmoothSupported.Space D) (f : Chart n → ℝ) (U : Set (Chart n)),IsOpen U → x ∈ U →
    ContDiffOn ℝ ∞ f U → RealGerm b x (P.weighted f) → T b = fderiv ℝ f x v

theorem GermDerivative.locality (ht : P.GermDerivative x v T) (b : SmoothSupported.Space D)
    (hb : RealGerm b x 0) : T b = 0 := by
  have hz : P.weighted (fun _ ↦ 0) = 0 := by
    ext y
    simp [weighted,delta_const]
  rw [ht b (fun _ ↦ 0) univ isOpen_univ (mem_univ _) contDiffOn_const (hz.symm ▸ hb)]
  simp

theorem GermDerivative.reduce (ht : P.GermDerivative x v T)
    (hd : x ∈ interior (D : Set (Chart n))) (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U)
    {k : ℕ} (hk : PointOrder T x i (k+1)) : PointOrder T x i k := by
  intro b f W hw hx' hf hb
  have h' := h.mono (inter_subset_left (s := U) (t := W))
  have hw' := ho.inter hw
  have hxw : x ∈ U ∩ W := ⟨hx,hx'⟩
  obtain ⟨F,g,hF,hg,h0,hg'⟩ := h'.lower_power hw' hxw (hf.mono inter_subset_right) i k
  obtain ⟨d,hd'⟩ := real_germ hd hw' hxw (h'.weighted hw' hF)
  have hr : RealGerm (d-b) x (fun y ↦ affine i x y ^ (k+1) * g y) := by
    unfold RealGerm at *
    filter_upwards [hd',hb,hw'.mem_nhds hxw] with y hy hy' hy''
    change (d y - b y).re = _
    rw [Complex.sub_re,hy,hy',hg' y hy'',add_sub_cancel_left]
  have he := hk _ g _ hw' hxw hg hr
  rw [map_sub,ht _ F _ hw' hxw hF hd',h0,zero_apply,zero_sub] at he
  exact neg_eq_zero.mp he

theorem Good.no_derivative (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U)
    (hd : x ∈ interior (D : Set (Chart n))) (hv : v i ≠ 0) : ¬ P.GermDerivative x v T := by
  intro ht
  obtain ⟨k,hk⟩ := point_order_finite hd ht.locality i
  have h0 : PointOrder T x i 0 := by
    induction k with
    | zero => exact hk
    | succ k ih => exact ih (ht.reduce hd h ho hx hk)
  have hf := (smooth_affine i x).contDiffOn (s := U)
  have hg := h.weighted ho hf
  obtain ⟨b,hb⟩ := real_germ hd ho hx hg
  have he := h0 b _ U ho hx hg (by simpa only [pow_zero,one_mul] using hb)
  rw [ht b _ _ ho hx hf hb,derivative_affine] at he
  exact hv he

end Divergence

end ANNS.GreeneWu
