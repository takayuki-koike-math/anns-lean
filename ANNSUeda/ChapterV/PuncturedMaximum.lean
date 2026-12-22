module

public import ANNSUeda.ChapterV.Growth

/-! # ANNS V.4.2 and 4.6(ii). An upper semicontinuous function tending to minus infinity at the hole. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


variable {K : Set X}

def penalized (u ψ : X → ℝ) (ε : ℝ) (x : X) := u x - ε * ψ x

theorem Slower.penalized_limit (h : Slower Z u ψ) (hd : Diverges Z ψ) (ha : 0 < a) :
    Tendsto (penalized u ψ a) (punctured Z) atBot := by
  apply tendsto_atBot.mpr
  intro M
  have hh := half_pos ha
  filter_upwards [h _ hh,hd.eventually (eventually_ge_atTop (-M/(a/2)))] with x hx hy
  have hl := (div_le_iff₀' hh).mp hy
  unfold penalized
  linarith [le_abs_self (u x)]

theorem penalized_upper (hu : UpperSemicontinuousOn u K) (hψ : ContinuousOn ψ K) (a : ℝ) :
    UpperSemicontinuousOn (penalized u ψ a) K := by
  unfold penalized
  simp only [sub_eq_add_neg]
  exact hu.add ((continuousOn_const (c := a)).mul hψ).neg.upperSemicontinuousOn

theorem maximum_off_center (hk : IsCompact K) (hne : (K \ Z).Nonempty)
    (hu : UpperSemicontinuousOn u (K \ Z)) (hd : Tendsto u (punctured Z) atBot) :
    ∃ x ∈ K \ Z, IsMaxOn u (K \ Z) x := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨V,ho,hs,hv⟩ := eventually_punctured.mp (hd.eventually (eventually_lt_atBot (u p)))
  have hsub : K \ V ⊆ K \ Z := fun _ h => ⟨h.1,fun hn => h.2 (hs hn)⟩
  have hpk : p ∈ K \ V := ⟨hp.1,fun hn => (hv p ⟨hn,hp.2⟩).false⟩
  obtain ⟨x,hx,hh⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨p,hpk⟩ (hk.diff ho) (hu.mono hsub)
  refine ⟨x,hsub hx,?_⟩
  intro y hy
  by_cases he : y ∈ V
  · exact (hv y ⟨he,hy.2⟩).le.trans (hh hpk)
  exact hh ⟨hy.1,he⟩

def OuterControl (Z K : Set X) (v : X → ℝ) : Prop :=
  ∃ y ∈ K \ interior K, y ∉ Z ∧ IsMaxOn v (K \ Z) y

theorem outer_of_no_max (hz : IsClosed Z) (hk : IsCompact K) (hne : (K \ Z).Nonempty)
    (hv : UpperSemicontinuousOn v (K \ Z)) (hd : Tendsto v (punctured Z) atBot)
    (hn : ∀ y ∈ interior K \ Z, ¬ IsLocalMax v y) : OuterControl Z K v := by
  obtain ⟨x,hx,hm⟩ := maximum_off_center hk hne hv hd
  refine ⟨x,⟨hx.1,?_⟩,hx.2,hm⟩
  intro h
  apply hn x ⟨h,hx.2⟩
  exact mem_of_superset ((isOpen_interior.sdiff hz).mem_nhds (show x ∈ interior K \ Z from
    ⟨h,hx.2⟩)) fun _ hy => hm ⟨interior_subset hy.1,hy.2⟩

theorem limit_boundary (h : ∀ ε : ℝ,0 < ε → OuterControl Z K (penalized u ψ ε))
    (hp : ∀ x ∈ K \ Z,0 ≤ ψ x)
    {x : X} (hx : x ∈ K \ Z) (hb : ∀ y ∈ K \ interior K,u y ≤ b) : u x ≤ b := by
  have ht : Tendsto (fun ε : ℝ => penalized u ψ ε x) (𝓝[>] 0) (𝓝 (u x)) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,sub_zero,penalized] using
      (tendsto_const_nhds (x := u x)).sub
        (h0.mul (tendsto_const_nhds (x := ψ x)))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨y,hy,hn,hm⟩ := h ε he
  exact (hm hx).trans ((sub_le_self _ (mul_nonneg (le_of_lt he) (hp y ⟨hy.1,hn⟩))).trans (hb y hy))

end
end ANNS.ChapterV
