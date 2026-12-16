module

public import ANNS.ChapterII.NormalizedLogWinding

/-! # ANNS Exercise II.2(i). Sum of logarithm jumps on any subdivision -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval

namespace ANNS.ChapterII

namespace AnnularExponential

/-- The jump from chart i to chart i+1 is the new log minus the old one.
There are N+1 arcs, including the arc which returns to the base point. -/
def crossings (N : ℕ) (t : ℕ → I) (g : ℕ → I → ℂ) : ℂ :=
  (∑ i ∈ Finset.range N, (g (i+1) (t (i+1)) - g i (t (i+1)))) + (g 0 0 - g N 1)

theorem integer_jump {z w : ℂ} (h : Exp z = Exp w) : ∃ m : ℤ, z - w = m := by
  apply (exp_one_iff _).mp
  rw [exp_sub,h,div_self']

theorem log_difference {S : Set I} (hs : IsPreconnected S) {g G : I → ℂ}
    (hg : ContinuousOn g S) (hG : ContinuousOn G S)
    (he : ∀ x ∈ S,Exp (g x) = Exp (G x)) {a : I} (ha : a ∈ S) :
    ∀ x ∈ S, g x - G x = g a - G a := by
  let d := g a - G a
  have hd : Exp d = 1 := by unfold d; rw [exp_sub, he a ha, div_self']
  have h : Set.EqOn (fun t ↦ g t * period) (fun t ↦ (G t + d) * period) S := by
    apply cov.eqOn_of_comp_eqOn hs (hg.mul continuousOn_const)
      ((hG.add continuousOn_const).mul continuousOn_const) _ ha
    · simp
    · intro t ht
      change cover (g t * period) = cover ((G t + d) * period)
      rw [cover_period,cover_period,exp_add,hd,mul_one,he t ht]
  intro t ht
  have hh : g t = G t + d := (mul_left_inj' period_ne).mp (h ht)
  rw [hh,add_sub_cancel_left]

/-- No choice of compatible branches is required, and no extra sign is
inserted in the definition of the crossing sum. -/
theorem exercise_II_2_i_crossings (f : C(I, ℂˣ)) (hf : f 1 = f 0)
    (N : ℕ) (t : ℕ → I) (g : ℕ → I → ℂ)
    (h0 : t 0 = 0) (h1 : t (N+1) = 1)
    (ht : ∀ i ≤ N, t i ≤ t (i+1))
    (hc : ∀ i ≤ N, ContinuousOn (g i) (Set.Icc (t i) (t (i+1))))
    (he : ∀ i ≤ N, ∀ x ∈ Set.Icc (t i) (t (i+1)), Exp (g i x) = f x) :
    crossings N t g = -(winding (loopClass (basedPhase f hf)) : ℂ) := by
  obtain ⟨G,hG⟩ := path_log f
  let d : ℕ → ℂ := fun i ↦ g i (t i) - G (t i)
  have endpt (i : ℕ) (hi : i ≤ N) : g i (t (i+1)) - G (t (i+1)) = d i :=
    log_difference isPreconnected_Icc (hc i hi) G.continuous.continuousOn
      (fun x hx ↦ (he i hi x hx).trans (hG x).symm)
      (Set.left_mem_Icc.mpr (ht i hi)) _ (Set.right_mem_Icc.mpr (ht i hi))
  have sum : (∑ i ∈ Finset.range N, (g (i+1) (t (i+1)) - g i (t (i+1)))) = d N - d 0 := by
    rw [← Finset.sum_range_sub d]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← endpt i (Nat.le_of_lt (Finset.mem_range.mp hi))]
    dsimp only [d]
    abel
  have e0 : d 0 = g 0 0 - G 0 := by simp [d,h0]
  have eN := endpt N le_rfl
  rw [h1] at eN
  rw [crossings,sum,e0,← eN,← winding_lift f hf G hG]
  abel

end AnnularExponential

end ANNS.ChapterII
