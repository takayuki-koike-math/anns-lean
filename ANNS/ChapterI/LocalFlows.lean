module

public import ANNS.ChapterI.OrdinaryDifferentialEquations
public import Mathlib.Topology.Connected.Clopen

/-! # ANNS I.4.16–I.4.19: local flows

Time differentiability, joint differentiability, and joint Ck regularity are
kept distinct. The existence and uniqueness arguments in this file use
Picard–Lindelöf and local Lipschitz continuity.
-/

@[expose] public section

open Set Metric Filter Function
open scoped Topology NNReal ContDiff

namespace ANNS.LocalFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time-differentiable family requested in Mini-Exercise I.4.18.
Functions are extended outside their stated domain solely to use ordinary derivatives. -/
structure IsTimeFlow (v : E → E) (U V : Set E) (ε : ℝ) (φ : ℝ → E → E) : Prop where
  time_pos : 0 < ε
  open_target : IsOpen U
  open_domain : IsOpen V
  domain_subset : V ⊆ U
  initial : ∀ x ∈ V, φ 0 x = x
  mapsTo : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ V, φ t x ∈ U
  hasDeriv : ∀ x ∈ V, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => φ s x) (v (φ t x)) t

/-- ANNS Definition I.4.16, including joint differentiability. -/
structure IsLocalFlow (v : E → E) (U V : Set E) (ε : ℝ) (φ : ℝ → E → E)
    : Prop extends IsTimeFlow v U V ε φ where
  differentiable : DifferentiableOn ℝ (uncurry φ) (Ioo (-ε) ε ×ˢ V)

/-- Appendix I.4.18: a single time interval works for all initial points in an open ball. -/
theorem exists_timeFlow [CompleteSpace E] {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε V φ, x₀ ∈ V ∧ IsTimeFlow v U V ε φ := by
  classical
  obtain ⟨L, N, hN, hLip⟩ := (hv.contDiffAt (hU.mem_nhds hx₀)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hN (hU.mem_nhds hx₀))
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hB : closedBall x₀ R ⊆ N ∩ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hL := hLip.mono (hB.trans inter_subset_left)
  let M : ℝ := L * R + ‖v x₀‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hbound (y : E) (hy : y ∈ closedBall x₀ R) : ‖v y‖ ≤ M := by
    calc
      _ ≤ ‖v y - v x₀‖ + ‖v x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ L * ‖y - x₀‖ + ‖v x₀‖ :=
        add_le_add (hL.norm_sub_le hy (mem_closedBall_self hR.le)) le_rfl
      _ ≤ L * R + ‖v x₀‖ := by
        gcongr
        exact mem_closedBall_iff_norm.mp hy
      _ ≤ M := by dsimp [M]; linarith
  have hsub (x : E) (hx : x ∈ ball x₀ (R / 2)) : closedBall x (R / 2) ⊆ closedBall x₀ R := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    have hx' := (mem_ball.mp hx).le
    linarith [dist_triangle y x x₀]
  let δ := ODE.timeRadius 1 (R / 2) (L + 1) M
  have hδ : 0 < δ := ODE.timeRadius_pos (by norm_num) (half_pos hR) (by positivity) hM
  have hex (x : E) (hx : x ∈ ball x₀ (R / 2)) : ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-δ) δ, γ t ∈ U ∧ HasDerivAt γ (v (γ t)) t := by
    have hd : ODE.Data (fun _ => v) 0 x 1 (R / 2) (L + 1) M := {
      time_pos := by norm_num
      space_pos := half_pos hR
      lipschitz_pos := by positivity
      bound_pos := hM
      continuous := (hv.continuousOn.mono ((hsub x hx).trans (hB.trans inter_subset_right))).comp
        continuousOn_snd (fun _ ht => ht.2)
      lipschitz := by
        intro t ht y hy z hz
        have hh := hL.norm_sub_le (hsub x hx hy) (hsub x hx hz)
        nlinarith [norm_nonneg (y - z)]
      bound := fun _ _ y hy => hbound y (hsub x hx hy) }
    obtain ⟨γ, hγ0, hγ, _⟩ := ChapterI.theorem_4_12 hd
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    have hh := hγ t (by simpa [δ] using ht)
    exact ⟨hB (hsub x hx hh.1.2) |>.2, hh.2⟩
  choose γ hγ using hex
  let φ : ℝ → E → E := fun t x => if hx : x ∈ ball x₀ (R / 2) then γ x hx t else x
  refine ⟨δ, ball x₀ (R / 2), φ, mem_ball_self (half_pos hR),
    hδ, hU, isOpen_ball, ?_, ?_, ?_, ?_⟩
  · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hR.le)) |>.trans
      (hB.trans inter_subset_right)
  · intro x hx
    simpa only [φ, dite_eq_left hx] using (hγ x hx).1
  · intro t ht x hx
    simpa only [φ, dite_eq_left hx] using ((hγ x hx).2 t ht).1
  · intro x hx t ht
    simpa only [φ, dite_eq_left hx] using ((hγ x hx).2 t ht).2

/-- Local uniqueness near any time at which two curves coincide. -/
theorem eventually_eq_of_eq {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {I : Set ℝ} (hI : IsOpen I) {γ η : ℝ → E}
    (hγ : ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (v (γ t)) t)
    (hη : ∀ t ∈ I, η t ∈ U ∧ HasDerivAt η (v (η t)) t)
    {t : ℝ} (ht : t ∈ I) (he : γ t = η t) : γ =ᶠ[𝓝 t] η := by
  obtain ⟨L, N, hN, hLip⟩ := (hv.contDiffAt (hU.mem_nhds (hγ t ht).1)).exists_lipschitzOnWith
  have hnγ : γ ⁻¹' N ∈ 𝓝 t := (hγ t ht).2.continuousAt.preimage_mem_nhds hN
  have hnη : η ⁻¹' N ∈ 𝓝 t := (hη t ht).2.continuousAt.preimage_mem_nhds (he ▸ hN)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hI.mem_nhds ht) (inter_mem hnγ hnη))
  have hh (s : ℝ) (hs : s ∈ Ioo (t - ε) (t + ε)) : s ∈ I ∧ γ s ∈ N ∧ η s ∈ N := by
    apply hb
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hu := ODE_solution_unique_of_mem_Ioo (v := fun _ => v) (s := fun _ => N)
    (fun _ _ => hLip) (show t ∈ Ioo (t - ε) (t + ε) from ⟨by linarith, by linarith⟩)
    (fun s hs => ⟨(hγ s (hh s hs).1).2, (hh s hs).2.1⟩)
    (fun s hs => ⟨(hη s (hh s hs).1).2, (hh s hs).2.2⟩) he
  filter_upwards [Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)] with s hs
  exact hu hs

/-- The coincidence set is closed and open on a connected time domain. -/
theorem eqOn_of_eq {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {γ η : ℝ → E} (hγ : ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (v (γ t)) t)
    (hη : ∀ t ∈ I, η t ∈ U ∧ HasDerivAt η (v (η t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (he : γ t₀ = η t₀) : EqOn γ η I := by
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hc
  have hcγ : Continuous (fun t : I => γ t) := continuousOn_iff_continuous_domRestrict.mp
    (fun t ht => (hγ t ht).2.continuousAt.continuousWithinAt)
  have hcη : Continuous (fun t : I => η t) := continuousOn_iff_continuous_domRestrict.mp
    (fun t ht => (hη t ht).2.continuousAt.continuousWithinAt)
  have hop : IsOpen {t : I | γ t = η t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (continuous_subtypeVal.tendsto t).eventually
      (eventually_eq_of_eq hU hv hI hγ hη t.property ht)
  have hu : {t : I | γ t = η t} = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hcγ hcη, hop⟩ ⟨⟨t₀, ht₀⟩, he⟩
  intro t ht
  have : (⟨t, ht⟩ : I) ∈ {s : I | γ s = η s} := by rw [hu]; trivial
  exact this

/-- Two time flows agree on the whole common time interval and initial-point domain. -/
theorem IsTimeFlow.unique {U V W : Set E} {v : E → E} {ε η : ℝ} {φ ψ : ℝ → E → E}
    (hφ : IsTimeFlow v U V ε φ) (hψ : IsTimeFlow v U W η ψ) (hv : ContDiffOn ℝ 1 v U) :
    ∀ x ∈ V ∩ W, ∀ t ∈ Ioo (-min ε η) (min ε η), φ t x = ψ t x := by
  intro x hx
  have hm : 0 < min ε η := lt_min hφ.time_pos hψ.time_pos
  have htφ (t : ℝ) (ht : t ∈ Ioo (-min ε η) (min ε η)) : t ∈ Ioo (-ε) ε :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have htψ (t : ℝ) (ht : t ∈ Ioo (-min ε η) (min ε η)) : t ∈ Ioo (-η) η :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have he := eqOn_of_eq hφ.open_target hv isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun t ht => ⟨hφ.mapsTo t (htφ t ht) x hx.1, hφ.hasDeriv x hx.1 t (htφ t ht)⟩)
    (fun t ht => ⟨hψ.mapsTo t (htψ t ht) x hx.2, hψ.hasDeriv x hx.2 t (htψ t ht)⟩)
    (show (0 : ℝ) ∈ Ioo (-min ε η) (min ε η) from ⟨neg_neg_of_pos hm, hm⟩)
    ((hφ.initial x hx.1).trans (hψ.initial x hx.2).symm)
  exact fun t ht => he ht

/-- The local group law needs only the time-flow equations and uniqueness, not joint smoothness. -/
theorem IsTimeFlow.add {U V : Set E} {v : E → E} {ε : ℝ} {φ : ℝ → E → E}
    (hφ : IsTimeFlow v U V ε φ) (hv : ContDiffOn ℝ 1 v U)
    {s t : ℝ} {x : E} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε)
    (hst : s + t ∈ Ioo (-ε) ε) (hx : x ∈ V) (hsx : φ s x ∈ V) :
    φ t (φ s x) = φ (s + t) x := by
  let lo := max (-ε) (-ε - s)
  let hi := min ε (ε - s)
  have h0 : (0 : ℝ) ∈ Ioo lo hi := by
    dsimp [lo, hi]
    exact ⟨max_lt (neg_neg_of_pos hφ.time_pos) (by linarith [hs.1]),
      lt_min hφ.time_pos (by linarith [hs.2])⟩
  have htt : t ∈ Ioo lo hi := by
    dsimp [lo, hi]
    exact ⟨max_lt ht.1 (by linarith [hst.1]), lt_min ht.2 (by linarith [hst.2])⟩
  have hpart (u : ℝ) (hu : u ∈ Ioo lo hi) : u ∈ Ioo (-ε) ε ∧ u + s ∈ Ioo (-ε) ε := by
    dsimp [lo, hi] at hu
    constructor
    · exact ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩
    · have h1 := (le_max_right _ _).trans_lt hu.1
      have h2 := hu.2.trans_le (min_le_right _ _)
      constructor <;> linarith
  have he := eqOn_of_eq hφ.open_target hv isOpen_Ioo (convex_Ioo lo hi).isPreconnected
    (γ := fun u => φ u (φ s x)) (η := fun u => φ (u + s) x)
    (fun u hu => ⟨hφ.mapsTo u (hpart u hu).1 _ hsx, hφ.hasDeriv _ hsx u (hpart u hu).1⟩)
    (fun u hu => ⟨hφ.mapsTo (u + s) (hpart u hu).2 x hx, by
      simpa only [one_smul, Function.comp_def, id_eq] using
        (hφ.hasDeriv x hx (u + s) (hpart u hu).2).scomp u ((hasDerivAt_id u).add_const s)⟩)
    h0 (by simpa using hφ.initial (φ s x) hsx)
  simpa only [add_comm t s] using he htt

end ANNS.LocalFlows

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.18, time-differentiable existence and local uniqueness.
The uniqueness statement is strengthened to the full common interval. -/
theorem miniExercise_4_18_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε V φ, x₀ ∈ V ∧ LocalFlows.IsTimeFlow v U V ε φ ∧
      ∀ η W ψ, LocalFlows.IsTimeFlow v U W η ψ →
        ∀ x ∈ V ∩ W, ∀ t ∈ Ioo (-min ε η) (min ε η), φ t x = ψ t x := by
  obtain ⟨ε, V, φ, hx, hφ⟩ := LocalFlows.exists_timeFlow hU hv hx₀
  exact ⟨ε, V, φ, hx, hφ, fun _ _ _ hψ => hφ.unique hψ hv⟩

end ANNS.ChapterI
