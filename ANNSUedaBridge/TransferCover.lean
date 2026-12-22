module

public import ANNSUedaBridge.TransferRegular

/-! # ANNS III.3.12. Lifting on regular values of a map restricted to a compact set. -/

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {K : Set E} {P : E → E} {φ : ℂ → E} {v : E}

/-- An unramified inverse branch over a holomorphic family of target values. The
boundary of the compact set must miss the family. No finiteness, covering,
surjectivity or a priori uniform separation of the fibres is required. -/
theorem regular_lift (hK : IsCompact K) (hP : ContinuousOn P K)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (ha : a ∈ ball 0 r) (hv : v ∈ K)
    (he : P v = φ a)
    (hreg : ∀ t ∈ ball 0 r, ∀ y ∈ K, P y = φ t →
      y ∈ interior K ∧ ∃ L : E ≃L[ℂ] E, HasStrictFDerivAt P (L : E →L[ℂ] E) y) :
    ∃ S : ℂ → E, DifferentiableOn ℂ S (ball 0 r) ∧ S a = v ∧
      ∀ t ∈ ball 0 r, S t ∈ K ∧ P (S t) = φ t := by
  let U := ball (0 : ℂ) r
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : ContractibleSpace U := (convex_ball (0 : ℂ) r).contractibleSpace ⟨a,ha⟩
  let _ : LocallyPathConnectedSpace U := isOpen_ball.locallyPathConnectedSpace
  let T := φ '' U
  let Q := P ∘ (Subtype.val : K → E)
  have hc : IsCoveringMapOn Q T := by
    apply IsCoveringMapOn.of_isLocalHomeomorphOn
      (continuousOn_iff_continuous_domRestrict.mp hP)
    have hp : IsLocalHomeomorphOn P (K ∩ P ⁻¹' T) := by
      rintro y ⟨hy, t,ht,het⟩
      obtain ⟨L,hL⟩ := (hreg t ht y hy het.symm).2
      exact ⟨hL.toOpenPartialHomeomorph P,hL.mem_toOpenPartialHomeomorph_source,rfl⟩
    refine hp.comp (forget_interior ?_) fun y hy => ⟨y.property,hy⟩
    rintro y ⟨t,ht,het⟩
    exact (hreg t ht y y.property het.symm).1
  let G : C(U,E) := ⟨U.domRestrict φ,
    continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn⟩
  obtain ⟨L,⟨hLa,hL⟩,_⟩ := hc.existsUnique_continuousMap_lifts G
    (a₀ := ⟨a,ha⟩) (e₀ := ⟨v,hv⟩) he (fun x => ⟨x,x.property,rfl⟩)
  let S : ℂ → E := fun t => if ht : t ∈ U then L ⟨t,ht⟩ else (0 : E)
  have hS : ∀ t (ht : t ∈ U), S t = (L ⟨t,ht⟩).val := fun t ht => by simp [S,ht]
  have hs : ∀ t ∈ U, S t ∈ K ∧ P (S t) = φ t := by
    intro t ht
    rw [hS t ht]
    exact ⟨(L ⟨t,ht⟩).property,congrFun hL ⟨t,ht⟩⟩
  have hcont : ContinuousOn S U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show U.domRestrict S = Subtype.val ∘ L from funext fun t => hS _ t.property]
    exact continuous_subtypeVal.comp L.continuous
  refine ⟨S,?_,(hS a ha).trans (congrArg Subtype.val hLa),hs⟩
  intro t ht
  obtain ⟨L',h'⟩ := (hreg t ht (S t) (hs t ht).1 (hs t ht).2).2
  have hi := h'.to_localInverse.hasFDerivAt.differentiableAt
  rw [(hs t ht).2] at hi
  have hct := hcont.continuousAt (isOpen_ball.mem_nhds ht)
  refine ((hi.comp t (hφ.differentiableAt (isOpen_ball.mem_nhds ht))).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds ht,hct.eventually h'.eventually_left_inverse]
    with x hx hix
  rw [comp_apply, ← (hs x hx).2]
  exact hix.symm

end Transfer
end
end ANNS.ChapterIII.Dynamics
