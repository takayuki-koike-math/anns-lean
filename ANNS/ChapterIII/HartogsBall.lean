module

public import ANNS.ChapterIII.HartogsContinuation
public import ANNS.ChapterIII.HartogsCoordinate
public import ANNS.ChapterIII.EuclideanBallHull

/-! # ANNS III.2.147. Compact sets in a Euclidean ball of complex dimension at least two -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

open ComplexTangent FubiniStudy ComplexGeometry
variable {n : ℕ}

theorem assembled (p : H n × ℂ) : FubiniStudy.sq (assemble n p) = level FubiniStudy.sq p := by
  rcases p with ⟨z,w⟩
  simp [level,FubiniStudy.sq,Fin.sum_univ_succ,add_comm]

theorem between_levels (hn : 0 < n) (hR : 0 < R) (hs : s < R^2) :
    ∃ z : H n,s < FubiniStudy.sq z ∧ FubiniStudy.sq z < R^2 := by
  obtain ⟨t,h,h'⟩ := exists_between (max_lt hs (pow_pos hR 2))
  obtain ⟨ht,ht'⟩ := max_lt_iff.mp h
  let i : Fin n := ⟨0,hn⟩
  have he : FubiniStudy.sq (Pi.single i (Real.sqrt t : ℂ)) = t := by
    rw [FubiniStudy.sq,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t),Real.sq_sqrt ht'.le]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    simp
  exact ⟨Pi.single i (Real.sqrt t : ℂ),by rwa [he],by rwa [he]⟩

theorem ball_connected (n : ℕ) (hR : 0 < R) :
    IsPreconnected (Domains.ball n R : Set (H n)) := by
  have h : StarConvex ℝ 0 (Domains.ball n R : Set (H n)) := by
    intro z hz a b ha hb he
    rw [smul_zero,zero_add]
    change FubiniStudy.sq (b • z) < R^2
    rw [← Complex.coe_smul,sq_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (FubiniStudy.sq_nonneg z)
      (show b^2 ≤ 1 by nlinarith)) hz
  have h0 : (0:H n) ∈ (Domains.ball n R : Set (H n)) := by
    change FubiniStudy.sq (0 : H n) < R^2
    simpa [FubiniStudy.sq] using pow_pos hR 2
  exact (h.isPathConnected h0).isConnected.isPreconnected

theorem ball_shell {K : Set (H n)} (hR : 0 < R) (hk : IsCompact K)
    (hs : K ⊆ Domains.ball n R) :
    ∃ s < R^2,∀ z ∈ K,FubiniStudy.sq z ≤ s := by
  rcases K.eq_empty_or_nonempty with rfl|h
  · exact ⟨0,pow_pos hR 2,fun _ h => h.elim⟩
  obtain ⟨z,hz,he⟩ := hk.exists_isMaxOn h smooth_sq.continuous.continuousOn
  exact ⟨FubiniStudy.sq z,hs hz,fun _ hy => he hy⟩

theorem kugelsatz_zero {K : Set (H (n+1))} {f : H (n+1) → ℂ}
    (hn : 0 < n) (hR : 0 < R) (hk : IsCompact K) (hs : K ⊆ Domains.ball (n+1) R)
    (hd : IsPreconnected ((Domains.ball (n+1) R : Set _) \ K))
    (hf : AnalyticOnNhd ℂ f ((Domains.ball (n+1) R : Set _) \ K)) :
    ∃ F, AnalyticOnNhd ℂ F (Domains.ball (n+1) R : Set _) ∧
      EqOn F f ((Domains.ball (n+1) R : Set _) \ K) ∧
      ∀ G,AnalyticOnNhd ℂ G (Domains.ball (n+1) R : Set _) →
        EqOn G f ((Domains.ball (n+1) R : Set _) \ K) → EqOn G F (Domains.ball (n+1) R) := by
  obtain ⟨s,hs',h⟩ := ball_shell hR hk hs
  refine extend_domain (assemble n) smooth_sq.continuous (Domains.ball (n+1) R).isOpen
    (ball_connected _ hR) (fun p => ?_) sdiff_subset hd hs' (between_levels hn hR hs') ?_ hf
  · change FubiniStudy.sq (assemble n p) < R^2 ↔ _
    rw [assembled]
  intro p hp ht
  rw [← assembled] at hp ht
  exact ⟨ht,fun he => hp.not_ge (h _ he)⟩

end ANNS.ChapterIII.Hartogs.Figure