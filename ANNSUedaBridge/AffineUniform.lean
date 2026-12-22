module

public import ANNSUedaBridge.AffineCompare

/-! # ANNS V.4.10. Uniform estimates in every precompact original chart. -/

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

open LinearPart
variable {L : HolBundle.Object A 1} {i j : J} {x : X} {y : Y}

namespace Presentation
variable {D : Presentation B J L}
variable {f : Y → ℝ} {C K : ℝ}

def PairBound (C a b : ℝ) : Prop :=
  1 + a ≤ C * (1 + b) ∧ 1 + b ≤ C * (1 + a)

theorem PairBound.mono {a b : ℝ} (h : PairBound C a b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (e : C ≤ K) : PairBound K a b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right e (by linarith)),
    h.2.trans (mul_le_mul_of_nonneg_right e (by linarith))⟩

theorem pair_of_shift {a b d H : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hC : 1 ≤ C) (e : |a-d| ≤ H) (h : d ≤ C*b ∧ b ≤ C*d) :
    PairBound (C*(1+H)) a b := by
  have hp := (abs_nonneg _).trans e
  obtain ⟨h₁,h₂⟩ := abs_le.mp e
  constructor
  · rw [mul_comm C,mul_assoc]
    exact (show 1+a ≤ (1+H)*(1+d) by nlinarith).trans
      (mul_le_mul_of_nonneg_left (by linarith [h.1]) (by linarith))
  · rw [mul_assoc]
    exact (show 1+b ≤ C*(1+d) by linarith [h.2]).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))

theorem PairBound.pole {a : ℝ} {w : ℂ} (h : PairBound C a ‖w‖)
    (hC : 1 ≤ C) (ht : 2*C ≤ a ∨ 2*C ≤ ‖w‖) :
    w ≠ 0 ∧ ‖w⁻¹‖⁻¹ / (2*C) ≤ a ∧ a ≤ 2*C * ‖w⁻¹‖⁻¹ := by
  rw [norm_inv,inv_inv]
  have hp : 0 < C := by linarith
  have ha : 1 ≤ a := by
    rcases ht with h'|h'
    · linarith
    exact le_of_mul_le_mul_left (by linarith [h.2]) hp
  have hw : 1 ≤ ‖w‖ := by
    rcases ht with h'|h'
    · exact le_of_mul_le_mul_left (by linarith [h.1]) hp
    linarith
  refine ⟨norm_pos_iff.mp (zero_lt_one.trans_le hw), (div_le_iff₀ (by positivity : 0 < 2*C)).mpr ?_,?_⟩
  · nlinarith [h.2]
  · nlinarith [h.1]

namespace Reduction
variable {t : D.Reduction} (p : Gauge t.unit)

theorem near (hf : ∀ y, p.ψ y ≤ f y ∧ f y ≤ p.ψ y + K) (hi : x ∈ D.U i) :
    ∃ W ∈ 𝓝 x, ∃ C : ℝ, 1 ≤ C ∧ ∀ y, D.π y ∈ W → PairBound C (f y) ‖D.w i y‖ := by
  obtain ⟨C,hC,W,hW,inside,hw⟩ := t.estimates hi
  let H := ‖p.h (i,x) x‖ + 1
  have hz := (p.prim.1 (i,x) x ⟨hi,t.mem x⟩).continuousAt.norm.eventually
    (Iio_mem_nhds (show ‖p.h (i,x) x‖ < H from lt_add_one _))
  refine ⟨W ∩ {z | ‖p.h (i,x) z‖ < H},inter_mem hW hz,C*(1+(H+|K|)),
    one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right (by unfold H; positivity)),?_⟩
  rintro y ⟨hy,hy'⟩
  apply pair_of_shift ((p.nonneg y).trans (hf y).1) (norm_nonneg _) hC _ (hw _ hy)
  have hl : ‖p.h (i,x) (D.π y)‖ < H := hy'
  have he := abs_le.mp ((p.distance (inside hy)).trans hl.le)
  exact abs_le.mpr ⟨by linarith [(hf y).1,abs_nonneg K],by linarith [(hf y).2,le_abs_self K]⟩

end Reduction
end Presentation

end
end ANNS.ChapterV.Affine
