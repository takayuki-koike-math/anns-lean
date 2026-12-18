module

public import Oka.AnalyticGermRing

/-! An elementary density argument for a pair of commuting ring maps in every power of a vertical ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct
variable {R S P C T : Type} [CommRing R] [CommRing S] [CommRing P] [CommRing C] [CommRing T]
variable (i : R →+* P) (j : S →+* P) (m : Ideal S)
variable (α : R →+* C) (β : S →+* C)

/-- The closed fibre is covered by the first factor. -/
def DenseFibre : Prop := ∀ p : P, ∃ r : R, p - i r ∈ m.map j

/-- Any subring containing both factors approximates all elements modulo
every power, provided it does so along the closed fibre using the first. -/
theorem approximate (d : DenseFibre i j m) (θ : T →+* P)
    (l : ∀ r, ∃ t, θ t = i r) (r : ∀ s, ∃ t, θ t = j s) (n : ℕ) (p : P) :
    ∃ t : T, p - θ t ∈ (m ^ n).map j := by
  rw [Ideal.map_pow]
  induction n generalizing p with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := d p
    obtain ⟨u,hu⟩ := l a
    suffices e : ∀ w ∈ m.map j, ∃ t, w - θ t ∈ m.map j ^ (n + 1) by
      obtain ⟨v,hv⟩ := e _ ha
      exact ⟨u + v,by rw [map_add,hu,← sub_sub]; exact hv⟩
    intro w hw
    change w ∈ Submodule.span P (j '' (m : Set S)) at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s,_,rfl⟩ := hw
      obtain ⟨t,ht⟩ := r s
      exact ⟨t,by rw [ht,sub_self]; exact Ideal.zero_mem _⟩
    | zero => exact ⟨0,by rw [map_zero,sub_self]; exact Ideal.zero_mem _⟩
    | add v w _ _ hv hw =>
      obtain ⟨s,hs⟩ := hv
      obtain ⟨t,ht⟩ := hw
      exact ⟨s + t,by rw [map_add,add_sub_add_comm]; exact Ideal.add_mem _ hs ht⟩
    | smul q w hw h =>
      obtain ⟨s,hs⟩ := ih q
      obtain ⟨t,ht⟩ := h
      refine ⟨s * t,?_⟩
      rw [smul_eq_mul,map_mul,show q * w - θ s * θ t =
        (q - θ s) * w + θ s * (w - θ t) from by ring]
      apply Ideal.add_mem _ _ (Ideal.mul_mem_left _ _ ht)
      rw [pow_succ]
      exact Ideal.mul_mem_mul hs hw
end Oka.Grauert.JetTensor
