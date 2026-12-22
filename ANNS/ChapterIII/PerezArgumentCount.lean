module

public import ANNS.ChapterIII.PerezArgumentFinite

/-! # ANNS v1.2, III.3.27. The total multiplicity is one -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ANNS.RootContinuity.Rouche
open scoped ENat

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {r : ℝ} {F V : ℂ → ℂ}

theorem Outer.count (o : Outer h F V r) (hh : ExteriorHolomorphic K h) (h₀ : 0 ∈ K)
    (hk : IsCompact K) (hc : IsConnected K) (ha : AnalyticOnNhd ℂ F K) :
    ∃ S, Zeros K (delta F) S ∧ (∑ x ∈ S, analyticOrderNatAt (delta F) x) = 1 := by
  have hn := o.finite hh.toExterior hc ha
  obtain ⟨S,hS⟩ := zeros_exist hk (delta_analytic ha) hn
  obtain ⟨d,hd,hw⟩ := argument_principle hh hk h₀ (delta_analytic ha) hn hS
  obtain ⟨s,hs,h⟩ := exists_between (lt_min hd o.wide)
  exact ⟨S,hS,(hw s hs (lt_min_iff.mp h).1).unique (o.winding hh h₀ hs (lt_min_iff.mp h).2)⟩

theorem singleton_of_sum {S : Finset ℂ} {m : ℂ → ℕ} (hs : 0 ∈ S)
    (hp : ∀ x ∈ S, 0 < m x) (he : (∑ x ∈ S, m x) = 1) : S = {0} ∧ m 0 = 1 := by
  have hcard : S.card ≤ 1 := calc
    S.card = ∑ _x ∈ S, (1:ℕ) := by simp
    _ ≤ ∑ x ∈ S, m x := Finset.sum_le_sum (fun x hx ↦ hp x hx)
    _ = 1 := he
  have e : S = {0} := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hs)
    (by simpa using hcard) |>.symm
  exact ⟨e,by simpa [e] using he⟩

theorem Outer.unique (o : Outer h F V r) (hh : ExteriorHolomorphic K h) (h₀ : 0 ∈ K)
    (hk : IsCompact K) (hc : IsConnected K) (ha : AnalyticOnNhd ℂ F K) (hf : F 0 = 0) :
    Zeros K (delta F) {0} ∧ analyticOrderAt (delta F) 0 = 1 := by
  obtain ⟨S,hS,hc'⟩ := o.count hh h₀ hk hc ha
  have hn := o.finite hh.toExterior hc ha
  have hp (x : ℂ) (hx : x ∈ S) : 0 < analyticOrderNatAt (delta F) x := by
    obtain ⟨hx',hz⟩ := (hS x).mp hx
    exact multiplicity_pos (delta_analytic ha x hx') (hn x hx') hz
  obtain ⟨e,he⟩ := singleton_of_sum ((hS 0).mpr ⟨h₀,by simp [delta,hf]⟩) hp hc'
  refine ⟨e ▸ hS,?_⟩
  rw [← Nat.cast_analyticOrderNatAt (hn 0 h₀),he,Nat.cast_one]

end ANNS.ChapterIII.Dynamics.Perez.Periodic
