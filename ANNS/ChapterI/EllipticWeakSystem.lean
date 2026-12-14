module

public import ANNS.ChapterI.EllipticWeakTopTerm

/-! # Local weak elliptic estimates for variable coefficients

The induction starts at order zero. It uses no prior weak derivatives of the input.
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
    {ψ F : Fin r → ℕ → Chart n → ℂ}

theorem weak_top_limit (hU : IsOpen U) (i : Fin n)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t)) (hf : ∀ a,LocallyNull U (F a))
    (he : ∀ ψ, InteriorTests U m ψ →
      Tendsto (weakSum (adjointTerms A (fun a ↦ delta i (F a))) ψ) atTop (𝓝 0))
    {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c)
    (hs : tsupport c ⊆ U) (hψ : ∀ b,TestFamily m (ψ b)) :
    Tendsto (fun t ↦ testTop A (fun a y ↦ conj (c y) * delta i (F a) t y)
      (fun b ↦ ψ b t)) atTop (𝓝 0) := by
  let φ := fun b t y ↦ c y * ψ b t y
  let G := fun a ↦ delta i (F a)
  let Z := fun t a y ↦ conj (c y) * G a t y
  have hh : InteriorTests U m φ :=
    ⟨fun b ↦ (hψ b).cut hc hcs,tsupport c,hs,hcs,Eventually.of_forall
      fun t b ↦ tsupport_mul_subset_left⟩
  have hv (a : Fin r) (z : FullIndex n r m) :
      Tendsto (fun t ↦ testPair (adjointTerms A G a z t)
          (diff (canonicalWord z.1.2) (φ z.2 t)) -
        weakLeading A (Z t) (fun b ↦ ψ b t) a z) atTop (𝓝 0) :=
    weak_top_scalar hU i (hF a) (hf a) (hψ z.2) hc hcs hs (hA z.1 a z.2) z.1
  have ht := tendsto_finsetSum Finset.univ fun a _ ↦
    tendsto_finsetSum Finset.univ fun z _ ↦ hv a z
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib,weakLeading_sum] at ht
  have hh' := (he _ hh).sub ht
  rw [sub_zero] at hh'
  refine hh'.congr' (Eventually.of_forall fun t ↦ ?_)
  exact sub_sub_cancel _ _

theorem weak_recovery (hU : IsOpen U) (i : Fin n)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hd : ∀ K ⊆ U, DualControlled A K)
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t)) (hf : ∀ a,LocallyNull U (F a))
    (he : ∀ ψ, InteriorTests U m ψ →
      Tendsto (weakSum (adjointTerms A (fun a ↦ delta i (F a))) ψ) atTop (𝓝 0))
    (a : Fin r) : LocallyNull U (delta i (F a)) := by
  intro K hk hK
  obtain ⟨c,hc,hcs,hs,h₁⟩ := cutoff_window hU hk hK
  have hcc : ContDiff ℝ ∞ (fun y ↦ conj (c y)) := Complex.conjCLE.contDiff.comp hc
  have hcs' : HasCompactSupport (fun y ↦ conj (c y)) :=
    hcs.comp_left (g := conj) (by simp)
  let v := fun t b ↦ multiplyCut hcc hcs' (quotients_smooth (hF b) [i] t)
  have hcut (t b) : tsupport (raw (v t) b) ⊆ tsupport c := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    apply hy
    change conj (c y) * _ = _
    rw [image_eq_zero_of_notMem_tsupport hn,map_zero,zero_mul]
  have hw := hd _ hs v hcut (fun b ψ ht ↦ by
    have hh := first_pair hU i (hF b) (hf b) hs hcs (ht.first_cut hc hcs)
    exact hh.congr' (Eventually.of_forall fun t ↦ testPair_mul _ c _))
    (fun ψ ht ↦ weak_top_limit hU i hA hF hf he hc hcs hs ht) a
  obtain ⟨u,hu,hv⟩ := hw
  refine ⟨u,hu,?_⟩
  filter_upwards [hv] with t ht
  filter_upwards [ht] with y hy hyK
  have heq : raw (v t) a y = delta i (F a) t y := by
    change conj (c y) * delta i (F a) t y = _
    rw [show c y = 1 from interior_subset (h₁ hyK),map_one,one_mul]
  exact (congrArg norm heq).ge.trans (hy (mem_univ _))

theorem weak_all_differences (hU : IsOpen U)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hd : ∀ K ⊆ U, DualControlled A K)
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t)) (hf : ∀ a,LocallyNull U (F a))
    (hr : RapidWeak U (adjointTerms A F)) (w : List (Fin n)) (a : Fin r) :
    LocallyNull U (quotients w (F a)) := by
  suffices H : ∀ k,∀ v : List (Fin n),v.length ≤ k →
      ∀ d,LocallyNull U (quotients v (F d)) from H _ w le_rfl a
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [show v = [] from List.length_eq_zero_iff.mp (by omega)]
    exact hf
  | succ k ih =>
    intro v hv
    cases v with
    | nil => exact hf
    | cons i v =>
      rw [List.length_cons] at hv
      apply weak_recovery hU i hA hd (fun d ↦ quotients_smooth (hF d) v) (ih v (by omega))
      exact fun _ ht ↦ weak_quotient_test hU hA hF hr (i::v)
        (fun z hz ↦ ih z (by rw [List.length_cons] at hz; omega)) ht

end ANNS.EllipticLocal
