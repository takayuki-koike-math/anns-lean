module

public import ANNS.ChapterI.CircleWeakDerivatives
public import ANNS.ChapterI.SelfAdjointDecomposition

/-! # Actual circle derivative domains and von Neumann adjoints

The partial operator acts on genuine L² classes and has the maximal weak domain.
Every order has the same domain as its adjoint, with the exact parity sign.
Even powers are self-adjoint including domains, not merely formally symmetric.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def circleDerivative (m : ℕ) : Operator.Map CircleL2 CircleL2 :=
  EllipticEstimate.realization (toCircleL2 (0+m))
    (zeroFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp (derivative 0 m))

theorem circleDerivative_graph (m : ℕ) (u v : CircleL2) :
    (u,v) ∈ (circleDerivative m).graph ↔ HasWeakCircleDerivative m u v := by
  rw [circleDerivative,EllipticEstimate.realization_graph _ _ (toCircleL2_injective (0+m)),
    weakCircleDerivative_iff_sobolev]
  change (∃ w : Space (0+m),(toCircleL2 (0+m) w,zeroFourierEquiv (derivative 0 m w))=(u,v)) ↔ _
  simp only [Prod.mk.injEq]

theorem circleDerivative_domain (m : ℕ) (u : CircleL2) :
    u ∈ (circleDerivative m).domain ↔ u ∈ range (toCircleL2 (0+m)) := by
  rw [LinearPMap.mem_domain_iff]
  simp only [circleDerivative_graph,weakCircleDerivative_iff_sobolev]
  constructor
  · rintro ⟨v,w,hw,_⟩
    exact ⟨w,hw⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,w,rfl,rfl⟩

theorem circleDerivative_dense (m : ℕ) : Dense ((circleDerivative m).domain : Set CircleL2) := by
  have he : ((circleDerivative m).domain : Set CircleL2)=range (toCircleL2 (0+m)) :=
    Set.ext (circleDerivative_domain m)
  rw [he]
  exact toCircleL2_dense (0+m)

theorem circleDerivative_smooth_graph (m : ℕ) (f : smoothCircle) :
    (zeroFourierEquiv (smoothFourierLM 0 f),
      zeroFourierEquiv (smoothFourierLM 0 (smoothDerivative m f))) ∈ (circleDerivative m).graph := by
  rw [circleDerivative_graph]
  have h := sobolev_weakCircleDerivative m (smoothFourierLM (0+m) f)
  change HasWeakCircleDerivative m
    (zeroFourierEquiv (lower (Nat.zero_le (0+m)) (smoothFourierLM (0+m) f))) _ at h
  rwa [lower_smoothFourier,derivative_smooth] at h

theorem circleDerivative_even_selfAdjoint (m : ℕ) :
    (circleDerivative (2*m)).adjoint=circleDerivative (2*m) := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (circleDerivative_dense (2*m))]
  ext p
  rw [Submodule.mem_adjoint_iff,circleDerivative_graph]
  have hs : (-1 : ℂ)^(2*m)=1 := by rw [pow_mul]; norm_num
  constructor
  · intro h f
    have H := h _ _ (circleDerivative_smooth_graph (2*m) f)
    rw [sub_eq_zero,zeroFourierEquiv_smooth,zeroFourierEquiv_smooth] at H
    simpa only [hs,one_mul] using H.symm
  · intro h a b hab
    obtain ⟨u,hu,hd⟩ := (weakCircleDerivative_iff_sobolev (2*m) p.1 p.2).mp h
    obtain ⟨v,hv,he⟩ := (weakCircleDerivative_iff_sobolev (2*m) a b).mp
      ((circleDerivative_graph (2*m) a b).mp hab)
    rw [← hu,← hd,← hv,← he]
    change inner ℂ (zeroFourierEquiv (derivative 0 (2*m) v))
        (zeroFourierEquiv (lower (Nat.zero_le (0+2*m)) u))-
      inner ℂ (zeroFourierEquiv (lower (Nat.zero_le (0+2*m)) v))
        (zeroFourierEquiv (derivative 0 (2*m) u))=0
    rw [zeroFourierEquiv.inner_map_map,zeroFourierEquiv.inner_map_map]
    apply sub_eq_zero.mpr
    simpa only [hs,one_mul] using (derivative_pairing (2*m) v u).symm

theorem circleDerivative_even_closed (m : ℕ) : (circleDerivative (2*m)).IsClosed := by
  exact (show IsSelfAdjoint (circleDerivative (2*m)) from circleDerivative_even_selfAdjoint m).isClosed

theorem circleDerivative_pairing {m : ℕ} {a b u v : CircleL2}
    (hab : HasWeakCircleDerivative m a b) (huv : HasWeakCircleDerivative m u v) :
    inner ℂ a v=(-1 : ℂ)^m*inner ℂ b u := by
  obtain ⟨w,rfl,rfl⟩ := (weakCircleDerivative_iff_sobolev m a b).mp hab
  obtain ⟨z,rfl,rfl⟩ := (weakCircleDerivative_iff_sobolev m u v).mp huv
  change inner ℂ (zeroFourierEquiv (lower (Nat.zero_le (0+m)) w))
      (zeroFourierEquiv (derivative 0 m z))=
    (-1 : ℂ)^m*inner ℂ (zeroFourierEquiv (derivative 0 m w))
      (zeroFourierEquiv (lower (Nat.zero_le (0+m)) z))
  rw [zeroFourierEquiv.inner_map_map,zeroFourierEquiv.inner_map_map]
  exact derivative_pairing m w z

theorem circleDerivative_adjoint_graph (m : ℕ) (u v : CircleL2) :
    (u,v) ∈ (circleDerivative m).adjoint.graph ↔
      HasWeakCircleDerivative m u ((-1 : ℂ)^m • v) := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (circleDerivative_dense m),Submodule.mem_adjoint_iff]
  constructor
  · intro h f
    have H := h _ _ (circleDerivative_smooth_graph m f)
    rw [sub_eq_zero,zeroFourierEquiv_smooth,zeroFourierEquiv_smooth] at H
    rw [inner_smul_right,H]
  · intro h a b hab
    have H := circleDerivative_pairing ((circleDerivative_graph m a b).mp hab) h
    rw [inner_smul_right] at H
    have hn : (-1 : ℂ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
    exact sub_eq_zero.mpr (mul_left_cancel₀ hn H).symm

theorem circleDerivative_adjoint_domain (m : ℕ) :
    (circleDerivative m).adjoint.domain=(circleDerivative m).domain := by
  ext u
  rw [LinearPMap.mem_domain_iff,LinearPMap.mem_domain_iff]
  simp only [circleDerivative_adjoint_graph,circleDerivative_graph]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,hv⟩
  · rintro ⟨v,hv⟩
    refine ⟨(-1 : ℂ)^m • v,?_⟩
    have hs : (-1 : ℂ)^m*(-1 : ℂ)^m=1 := by rw [← mul_pow]; norm_num
    simpa only [smul_smul,hs,one_smul] using hv

theorem circleDerivative_adjoint_value (m : ℕ) (u : (circleDerivative m).domain) :
    (u.val,(-1 : ℂ)^m • circleDerivative m u) ∈ (circleDerivative m).adjoint.graph := by
  rw [circleDerivative_adjoint_graph]
  have hs : (-1 : ℂ)^m*(-1 : ℂ)^m=1 := by rw [← mul_pow]; norm_num
  simpa only [smul_smul,hs,one_smul] using
    ((circleDerivative_graph m _ _).mp ((circleDerivative m).mem_graph u))

end ANNS.CircleSobolev
