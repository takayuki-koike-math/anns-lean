module

public import ANNSUedaBridge.SmoothCounterexample
public import Mathlib.Topology.Homotopy.Lifting

/-! # ANNS III.3.12. The derivative normal to the parameter. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Transfer
variable {X : Type*} [TopologicalSpace X] {U : Set X}
variable {r R δ : ℝ} {a b c z w : ℂ} {g : ℂ → ℂ} {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}


/-- Invertibility of the derivative of the skew product is a one-variable test. -/
theorem regular_skew (hF : AnalyticAt ℂ F p)
    (hv : deriv (fun z => F (p.1,z)) p.2 ≠ 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt (fun q => (q.1,F q)) (L : _ →L[ℂ] _) p := by
  let D := fderiv ℂ F p
  let T := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod D
  have hd : D (0,1) ≠ 0 := by
    have H : HasDerivAt (fun z => F (p.1,z)) (D (0,1)) p.2 :=
      hF.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' _))
    exact H.deriv ▸ hv
  have hinj : LinearMap.ker T.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ h
    have hx : x = 0 := congrArg Prod.fst h
    subst x
    have hy : D (0,y) = 0 := congrArg Prod.snd h
    rw [show ((0,y) : ℂ × ℂ) = y • ((0,1) : ℂ × ℂ) by simp [Prod.smul_mk],
      map_smul, smul_eq_mul] at hy
    rw [(mul_eq_zero.mp hy).resolve_right hd]
    rfl
  have hsur : LinearMap.range T.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hinj))
  exact ⟨ContinuousLinearEquiv.ofBijective T hinj hsur,
    hasStrictFDerivAt_fst.prodMk hF.hasStrictFDerivAt⟩

/-- Forgetting a constraint is a local homeomorphism in its interior. -/
theorem forget_interior {S : Set U} (h : ∀ x ∈ S, (x : X) ∈ interior U) :
    IsLocalHomeomorphOn (Subtype.val : U → X) S := by
  refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr fun x hx => ?_
  let V := (Subtype.val : U → X) ⁻¹' interior U
  refine ⟨V, (isOpen_interior.preimage continuous_subtypeVal).mem_nhds (h x hx),
    ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal, ?_⟩⟩
  suffices range (V.domRestrict (Subtype.val : U → X)) = interior U by
    rw [this]
    exact isOpen_interior
  exact Set.ext fun y => ⟨by rintro ⟨t,rfl⟩; exact t.property,
    fun hy => ⟨⟨⟨y,interior_subset hy⟩,hy⟩,rfl⟩⟩

end Transfer
end
end ANNS.ChapterIII.Dynamics
