module

public import ANNS.ChapterI.UnboundedAdjoint
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # ANNS I.6.20(iii–iv): Hörmander's range criterion

The Appendix's functional on the actual adjoint range is constructed by descending
through the kernel. Hahn–Banach and Riesz representation then give an actual
preimage; no closed-range hypothesis or external input is introduced.
-/

@[expose] public section

open Set Topology
open scoped InnerProductSpace LinearPMap

namespace ANNS.Operator

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X]

/-- The bounded functional on the adjoint range used in I.6.20(iii), including its norm. -/
theorem exists_range_functional (T : Map X Y) (v : Y) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : T.adjoint.domain, ‖Hilbert.innerANNS u.val v‖ ≤ C * ‖T.adjoint u‖) :
    ∃ ℓ : StrongDual ℂ T.adjoint.toFun.range,
      (∀ u : T.adjoint.domain, ℓ (T.adjoint.toFun.rangeRestrict u) =
        Hilbert.innerANNS u.val v) ∧ ‖ℓ‖ ≤ C := by
  let f := T.adjoint.toFun
  let g : T.adjoint.domain →L[ℂ] ℂ := (innerSL ℂ v).comp T.adjoint.domain.subtypeL
  have hk : f.ker ≤ g.ker := by
    intro u hu
    have h := hb u
    have hfu : T.adjoint u = 0 := hu
    rw [hfu, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  let e := f.quotKerEquivRange
  let q := f.ker.liftQ g.toLinearMap hk
  let l : f.range →ₗ[ℂ] ℂ := q.comp e.symm.toLinearMap
  have hl (u : T.adjoint.domain) : l (f.rangeRestrict u) = Hilbert.innerANNS u.val v := by
    change q (e.symm (e (f.ker.mkQ u))) = _
    rw [e.symm_apply_apply]
    rfl
  have hlb (x : f.range) : ‖l x‖ ≤ C * ‖x‖ := by
    obtain ⟨u, hu⟩ := x.property
    have he : x = f.rangeRestrict u := Subtype.ext hu.symm
    rw [he, hl]
    exact hb u
  refine ⟨l.mkContinuous C hlb, hl, ?_⟩
  exact ContinuousLinearMap.opNorm_le_bound _ hC hlb

variable [CompleteSpace Y]

/-- Hörmander's criterion concerns the actual range, not its closure. -/
theorem mem_range_iff_adjoint_bound (T : Map X Y) (hd : Dense (T.domain : Set X))
    (hc : T.IsClosed) (v : Y) :
    v ∈ T.toFun.range ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : T.adjoint.domain, ‖Hilbert.innerANNS u.val v‖ ≤ C * ‖T.adjoint u‖ := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨‖x.val‖, norm_nonneg _, fun u ↦ ?_⟩
    change ‖inner ℂ (T x) u.val‖ ≤ _
    rw [(LinearPMap.adjoint_isFormalAdjoint hd).symm x u]
    exact norm_inner_le_norm _ _
  · rintro ⟨C, hC, hb⟩
    obtain ⟨ℓ, hℓ, _⟩ := exists_range_functional T v hC hb
    obtain ⟨f, hf, _⟩ := exists_extension_norm_eq T.adjoint.toFun.range ℓ
    let x := (InnerProductSpace.toDual ℂ X).symm f
    have hx (u : T.adjoint.domain) : inner ℂ v u.val = inner ℂ x (T.adjoint u) := by
      rw [InnerProductSpace.toDual_symm_apply]
      exact ((hf (T.adjoint.toFun.rangeRestrict u)).trans (hℓ u)).symm
    have hm : x ∈ T.adjoint.adjoint.domain :=
      T.adjoint.mem_adjoint_domain_of_exists x ⟨v, hx⟩
    have he : T.adjoint.adjoint ⟨x, hm⟩ = v :=
      LinearPMap.adjoint_apply_eq (adjoint_dense T hd hc) _ hx
    have hr : v ∈ T.adjoint.adjoint.toFun.range := ⟨⟨x, hm⟩, he⟩
    rwa [adjoint_adjoint T hd hc] at hr

end ANNS.Operator

namespace ANNS.ChapterI

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X]

/-- I.6.20(iii): the prescribed functional on the actual adjoint range is well-defined,
linear and continuous, and its operator norm is at most the given bound. -/
theorem mini_6_20_iii (T : Operator.Map X Y) (v : Y) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : T.adjoint.domain, ‖Hilbert.innerANNS u.val v‖ ≤ C * ‖T.adjoint u‖) :
    ∃ ℓ : StrongDual ℂ T.adjoint.toFun.range,
      (∀ u : T.adjoint.domain, ℓ (T.adjoint.toFun.rangeRestrict u) =
        Hilbert.innerANNS u.val v) ∧ ‖ℓ‖ ≤ C :=
  Operator.exists_range_functional T v hC hb

/-- I.6.20(iv), equation (10): Hörmander's range criterion. -/
theorem mini_6_20_iv [CompleteSpace Y] (T : Operator.Map X Y)
    (hd : Dense (T.domain : Set X)) (hc : T.IsClosed) (v : Y) :
    v ∈ T.toFun.range ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : T.adjoint.domain, ‖Hilbert.innerANNS u.val v‖ ≤ C * ‖T.adjoint u‖ :=
  Operator.mem_range_iff_adjoint_bound T hd hc v

end ANNS.ChapterI
