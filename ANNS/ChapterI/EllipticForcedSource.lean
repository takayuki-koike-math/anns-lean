module

public import ANNS.ChapterI.EllipticForcedTests

/-! # A smooth source has locally bounded differences of every order
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {U K : Set (Chart n)}
    {H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    {ψ F G : Fin r → ℕ → Chart n → ℂ}
    {σ : ℕ → ℂ}


theorem scaled_constant_null (hs : Tendsto σ atTop (𝓝 0)) (hK : IsCompact K) :
    Vanishes K (fun t _ ↦ σ t) := by
  obtain ⟨c,hc,hcs,_,hh⟩ := cutoff_window isOpen_univ (subset_univ _) hK
  let f : Cut n := ⟨ofContDiff _ _ c hc,hcs⟩
  let u := jet (zeroIndex n) f
  refine ⟨fun t ↦ σ t • u,?_,Eventually.of_forall fun t ↦ ?_⟩
  · simpa using (hs.smul (tendsto_const_nhds (x := u))).norm
  · filter_upwards [Lp.coeFn_smul (σ t) u,jet_value f] with y hy hz hyK
    rw [hy,Pi.smul_apply,hz,show f.val.val y = 1 from interior_subset (hh hyK),smul_eq_mul,
      mul_one]

theorem scaled_source_null (hs : Tendsto σ atTop (𝓝 0)) {f : Chart n → ℂ}
    (hf : ContDiff ℝ ∞ f) (w : List (Fin n)) :
    LocallyNull U (quotients w (scaled σ (fun _ ↦ f))) := by
  intro K _ hK
  obtain ⟨D,hD⟩ := regularFactor_of_smooth hf w K hK
  unfold scaled
  rw [quotients_scale]
  exact ((scaled_constant_null hs hK).mul_family hD).congr fun _ _ _ ↦ mul_comm _ _

theorem ForcedWeak.source_limit (h : ForcedWeak U H G)
    (hg : ∀ a,LocallyNull U (G a)) (ht : InteriorTests U m ψ) :
    Tendsto (weakSum H ψ) atTop (𝓝 0) := by
  have he : Tendsto (fun t ↦ weakSum H ψ t - sourcePair G ψ t) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using h ψ ht 0
  obtain ⟨hb,K,hk,hK,hs⟩ := ht
  have hq (a) : Tendsto (fun t ↦ testPair (G a t) (ψ a t)) atTop (𝓝 0) := by
    apply (hg a K hk hK).pair ((hb a).value K)
    filter_upwards [hs] with t ht x hx
    exact Or.inr (image_eq_zero_of_notMem_tsupport (fun h ↦ hx (ht a h)))
  have hv : Tendsto (sourcePair G ψ) atTop (𝓝 0) := by
    unfold sourcePair
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ ↦ hq a)
  simpa only [sub_add_cancel,add_zero] using he.add hv

def WeakDifferenceBound (U : Set (Chart n)) (H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ) :=
  ∀ w ψ,InteriorTests U m ψ →
    Tendsto (weakSum (fun a z ↦ quotients w (H a z)) ψ) atTop (𝓝 0)

theorem ForcedWeak.difference_bound (hU : IsOpen U)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t))
    {g : Fin r → Chart n → ℂ} (hg : ∀ a,ContDiff ℝ ∞ (g a))
    (h : ForcedWeak U (adjointTerms A F) (fun a _ ↦ g a)) (hs : Tendsto σ atTop (𝓝 0)) :
    WeakDifferenceBound U (adjointTerms A (fun a ↦ scaled σ (F a))) := by
  intro w ψ ht
  have hr := (h.scale hs).iterate hU
    (adjointTerms_smooth hA (fun a t ↦ contDiff_const.mul (hF a t)))
    (fun a _ ↦ contDiff_const.mul (hg a)) w
  exact hr.source_limit (fun a ↦ scaled_source_null hs (hg a) w) ht

end ANNS.EllipticLocal
