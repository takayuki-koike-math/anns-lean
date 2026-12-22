module

public import ANNS.ChapterIII.KazamaPull

/-! # ANNS III.2.199. Uniqueness of both components gives naturality of the averages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}

theorem Fits.inverse (k : Fits a s t r R) (p : 0 < r) (q : 0 < s) :
    ‖a⁻¹‖ * s⁻¹ ≤ r⁻¹ := by
  rw [norm_inv,← mul_inv]
  exact (inv_le_inv₀ (mul_pos (norm_pos_iff.mpr k.nz) q) p).mpr k.left

theorem transport {v : ℂ} (hf : Regular U r R F) (hg : Regular V s t G)
    (p : 0 < r) (h : r < R) (q : 0 < s) (j : s < t)
    (k : Fits a s t r R) (hv : v ∈ U) (hw : w ∈ V)
    (e : ∀ z ∈ annulus s t,G (z,w) = F (a*z,v)) :
    (∀ z, ‖z‖ < t → plus s t G (z,w) = plus r R F (a*z,v)) ∧
    (∀ z, ‖z‖ < s⁻¹ → minus s t G (z,w) = minus r R F (a⁻¹*z,v)) := by
  have L : DifferentiableOn ℂ (fun z => plus r R F (a*z,v)) (ball 0 t) :=
    (plus_hol hf p h).differentiableOn.comp
      (((differentiable_const _).mul differentiable_id).prodMk (differentiable_const _)).differentiableOn
      (fun _ hz => ⟨mem_ball_zero_iff.mpr (preimage_lt k.nz k.right (mem_ball_zero_iff.mp hz)),hv⟩)
  have N : DifferentiableOn ℂ (fun z => minus r R F (a⁻¹*z,v)) (ball 0 s⁻¹) :=
    (minus_hol hf p h).differentiableOn.comp
      (((differentiable_const _).mul differentiable_id).prodMk (differentiable_const _)).differentiableOn
      (fun _ hz => ⟨mem_ball_zero_iff.mpr (preimage_lt (inv_ne_zero k.nz) (k.inverse p q)
        (mem_ball_zero_iff.mp hz)),hv⟩)
  have d := SphereDifference.unique_normalization q j (hol_slice hg hw) L N
    (by rw [mul_zero,minus_zero]) (by
      intro z hz
      change plus r R F (a*z,v) + minus r R F (a⁻¹*z⁻¹,v) = G (z,w)
      rw [e z hz,← mul_inv]
      exact AnnularCauchy.split p h (hol_slice hf hv) (k.point hz))
  exact ⟨fun _ hz => d.1 (mem_ball_zero_iff.mpr hz),fun _ hz => d.2 (mem_ball_zero_iff.mpr hz)⟩

theorem mean_pull (p : 0 < r) (h : r < R) (q : 0 < s) (j : s < t)
    (k : Fits a s t r R) (v : MapsTo (u * ·) (V : Set ℂ) U) (f : Band U r R) (w : V) :
    values V (bandMean q j (pull k v f)) w =
      values U (bandMean p h f) ⟨u*w.val,v w.property⟩ := by
  have d := (transport (regular_rep f) (regular_rep (pull k v f)) p h q j k
    (v w.property) w.property (by
      intro z hz
      let x : patch V s t := ⟨(z,w.val),hz,w.property⟩
      exact (read_eq _ x).symm.trans ((read_pull k v f x).trans (read_eq f (liftBand k v x))))).1
    0 (by rw [norm_zero];exact q.trans j)
  rw [mul_zero] at d
  exact d

theorem mean_restrict (p : 0 < r) (h : r < R) (q : 0 < s) (j : s < t)
    (l : r ≤ s) (m : t ≤ R) (e : V ≤ U) (f : Band U r R) (w : V) :
    values V (bandMean q j (restrictBand l m e f)) w =
      values U (bandMean p h f) ⟨w.val,e w.property⟩ := by
  rw [restrictBand,mean_pull p h]
  exact congrArg (values U (bandMean p h f)) (Subtype.ext (one_mul _))

theorem mean_embed (p : 0 < r) (h : r < R) (f : Space U) :
    bandMean p h (embed r R f) = f := by
  apply values_ext
  intro w
  have d := SphereDifference.unique_normalization p h (hol_slice (regular_rep (embed r R f)) w.property)
    (differentiableOn_const (values U f w)) (differentiableOn_const (0 : ℂ)) rfl (by
      intro z hz
      let x : patch U r R := ⟨(z,w.val),hz,w.property⟩
      rw [add_zero]
      exact (read_embed f x).symm.trans (read_eq _ x))
  exact d.1 (mem_ball_self (p.trans h))

end ANNS.ChapterIII.Kazama.Suspension
