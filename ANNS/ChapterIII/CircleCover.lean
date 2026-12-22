module

public import ANNS.ChapterIII.CircleArcLength

/-! # Transferring density through the covering of the circle

For a strictly invariant measurable set, the proportion of its complement
in a shrinking window bounds the measure of its complement on a whole turn.
Only the original map and its forward iterates act on sets of positive
length. We never differentiate the topological conjugacy.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal

namespace ANNS.ChapterIII.Dynamics.Denjoy

noncomputable section

variable {H f : CircleDeg1Lift} {a b p : ℤ} {q : ℕ} {x A B α : ℝ}

private theorem rearranged_lengths (A B : ℝ) (f : CircleDeg1Lift)
    (ha : a*p + b*q = 1) (hq : 0 < q) :
    ∑ i ∈ Finset.range q, (f^[index a q i] B - f^[index a q i] A) =
    ∑ i ∈ Finset.range q, (f^[i] B - f^[i] A) := by
  let e (i : Fin q) : Fin q := ⟨index a q (i.val+0), (index_spec ha hq _).1⟩
  have hin : Injective e := fun i j h =>
    Fin.ext (index_inj ha hq 0 i.val j.val i.isLt j.isLt (congrArg Fin.val h))
  refine Finset.sum_bij (fun i _ => index a q (i+0)) (fun i _ =>
    Finset.mem_range.mpr (index_spec ha hq _).1) (fun i hi j hj =>
    index_inj ha hq 0 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)) ?_ ?_
  · intro j hj
    obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp hin) ⟨j,Finset.mem_range.mp hj⟩
    exact ⟨i,Finset.mem_range.mpr i.isLt,congrArg Fin.val hi⟩
  · intro i _
    rw [add_zero]

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {P : ℝ → T} {g : T → T}

omit [MeasurableSpace T] in
private theorem projection_iterate {s : Set T} (hs : g ⁻¹' s = s)
    (hc : Semiconj P f g) (hper : Periodic P 1) (p a : ℤ) (q : ℕ) (i : ℤ) (v : ℝ) :
    P (grid f p a q v i) ∈ s ↔ P v ∈ s := by
  have h (k : ℤ) : Periodic P (k:ℝ) := by simpa using hper.zsmul k
  have hi (n : ℕ) : g^[n] (P v) ∈ s ↔ P v ∈ s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',← mem_preimage,hs]
      exact ih
  rw [grid,h, hc.iterate_right]
  exact hi _

/-- For every window, the normalized arc length of an invariant complement
is bounded by a fixed multiple of its proportion in the window. -/
theorem transfer_window {s : Set T} (hms : MeasurableSet s) (hgs : g ⁻¹' s = s)
    (hp : ∀ t : ℝ, MeasurePreserving P (volume.restrict (Ioc t (t+1))) μ)
    (hper : Periodic P 1) (hc : Semiconj P f g)
    (hd : Differentiable ℝ f) (hpos : ∀ z, 0 < deriv f z)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, |Real.log (deriv f x) - Real.log (deriv f y)| ≤ L * |x-y|)
    (hs : ∀ z, H (f z) = H z + α) (hcop : IsCoprime p (q:ℤ))
    (he : |(q:ℝ)*α - p| < 1 / (q:ℝ)) (w : Window H q x A B) :
    μ.real sᶜ ≤ 8 * (Real.exp (8*L) * (volume.real (Icc A B \ P ⁻¹' s) / (B-A))) := by
  obtain ⟨a,b,ha⟩ := hcop
  have hab := w.ordered.1.trans w.ordered.2
  let W := Icc A B \ P ⁻¹' s
  let U (i : ℕ) : ℝ → ℝ := fun z => grid f p a q z i
  have hcU (i : ℕ) : Continuous (U i) := (hd.continuous.iterate _).add continuous_const
  let V (i : ℕ) := U i '' W ∩ Ioc x (x+1)
  have hv : P ⁻¹' sᶜ ∩ Ioc x (x+1) ⊆ ⋃ i ∈ Finset.range q, V i := by
    rintro u ⟨hnu,hu⟩
    obtain ⟨i,hi,hl,hr⟩ := window_covers hs ha he w u (Ioc_subset_Icc_self hu)
    have hmu : u ∈ Icc (U i A) (U i B) := ⟨hl,hr⟩
    obtain ⟨v,hv,hvu⟩ := intermediate_value_Icc hab.le (hcU i).continuousOn hmu
    refine mem_iUnion₂.mpr ⟨i,hi,⟨v,⟨hv,?_⟩,hvu⟩,hu⟩
    intro hvs
    apply hnu
    rw [← hvu]
    exact (projection_iterate hgs hc hper p a q i v).mpr hvs
  have hfin : volume (⋃ i ∈ Finset.range q, V i) ≠ ∞ :=
    measure_ne_top_of_subset (iUnion₂_subset (fun _ _ => inter_subset_right)) (measure_mono Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  let R := Real.exp (8*L) * (volume.real W / (B-A))
  have hr : 0 ≤ R := mul_nonneg (Real.exp_pos _).le (div_nonneg measureReal_nonneg (sub_pos.mpr hab).le)
  have hw := window_bound hs ha he w
  have ht : μ.real sᶜ = volume.real (P ⁻¹' sᶜ ∩ Ioc x (x+1)) :=
    congrArg ENNReal.toReal (lift_measure hp x hms.compl).symm
  calc
    _ ≤ ∑ i ∈ Finset.range q, volume.real (V i) :=
      ht.trans_le ((measureReal_mono hv hfin).trans (measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ i ∈ Finset.range q, (f^[index a q i] B - f^[index a q i] A) * R := by
      apply Finset.sum_le_sum
      intro i _
      have hi : volume (U i '' W) ≠ ∞ := measure_ne_top_of_subset
        (image_mono (show W ⊆ Icc A B from sdiff_subset))
        (isCompact_Icc.image (hcU i)).measure_lt_top.ne
      refine (measureReal_mono inter_subset_left hi).trans ?_
      exact stretch_on_window hd hpos hL hl hw hab _ (index_spec ha w.positive (i:ℤ)).1.le
        ((((i:ℤ) - index a q i * p) / (q:ℤ) : ℤ):ℝ) sdiff_subset
    _ ≤ 8 * R := by
      rw [← Finset.sum_mul, rearranged_lengths _ _ _ ha w.positive]
      exact mul_le_mul_of_nonneg_right hw hr

end
end ANNS.ChapterIII.Dynamics.Denjoy
