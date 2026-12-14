module

public import ANNS.ChapterI.FlowRegularity
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The coordinate geodesic spray, ANNS Mini-Exercise I.8.3

This is the literal finite-sum formula (392) and its equivalence with the
second-order coordinate equation in Appendix pp. 846-847. The global
Levi-Civita construction and compatibility of charts are separate work.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function
open scoped ContDiff Topology

namespace ANNS.GeodesicSprayCoordinates

variable {n : ℕ}
abbrev Coordinates (n : ℕ) := Fin n → ℝ

def acceleration (Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ)
    (x w : Coordinates n) : Coordinates n :=
  fun k ↦ -(∑ i,∑ j,Γ x k i j * w i * w j)

def spray (Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ)
    (z : Coordinates n × Coordinates n) : Coordinates n × Coordinates n :=
  (z.2,acceleration Γ z.1 z.2)

theorem spray_smooth {Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ}
    {U : Set (Coordinates n)} (hΓ : ∀ k i j,ContDiffOn ℝ ∞ (fun x ↦ Γ x k i j) U) :
    ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ univ) := by
  apply contDiffOn_snd.prodMk
  apply contDiffOn_pi.mpr
  intro k
  change ContDiffOn ℝ ∞ (fun z : Coordinates n × Coordinates n ↦
    -(∑ i,∑ j,Γ z.1 k i j * z.2 i * z.2 j)) (U ×ˢ univ)
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  have hc : ContDiffOn ℝ ∞ (fun z : Coordinates n × Coordinates n ↦ Γ z.1 k i j)
      (U ×ˢ univ) := (hΓ k i j).comp contDiffOn_fst (fun _ hz ↦ hz.1)
  have hw : ∀ i,ContDiffOn ℝ ∞ (fun z : Coordinates n × Coordinates n ↦ z.2 i)
      (U ×ˢ univ) := contDiffOn_pi.mp contDiffOn_snd
  exact (hc.mul (hw i)).mul (hw j)

theorem spray_zero (Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ) (x : Coordinates n) :
    spray Γ (x,0)=0 := by
  ext k <;> simp [spray,acceleration]

theorem first_order_iff (Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ)
    (γ δ : ℝ → Coordinates n) (t : ℝ) :
    HasDerivAt (fun u ↦ (γ u,δ u)) (spray Γ (γ t,δ t)) t ↔
      HasDerivAt γ (δ t) t ∧ HasDerivAt δ (acceleration Γ (γ t) (δ t)) t := by
  constructor
  · intro h
    constructor
    · simpa [spray,comp_def] using
        (ContinuousLinearMap.fst ℝ (Coordinates n) (Coordinates n)).hasFDerivAt.comp_hasDerivAt t h
    · simpa [spray,comp_def] using
        (ContinuousLinearMap.snd ℝ (Coordinates n) (Coordinates n)).hasFDerivAt.comp_hasDerivAt t h
  · rintro ⟨hγ,hδ⟩
    exact hγ.prodMk hδ

/-- The velocity component is forced to equal the derivative, and the derivative
satisfies the coordinate geodesic equation. -/
theorem integral_iff_geodesic (Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ)
    (γ δ : ℝ → Coordinates n) {S : Set ℝ} (hS : IsOpen S) :
    (∀ t ∈ S,HasDerivAt (fun u ↦ (γ u,δ u)) (spray Γ (γ t,δ t)) t) ↔
      (∀ t ∈ S,δ t=deriv γ t) ∧
      (∀ t ∈ S,HasDerivAt γ (deriv γ t) t ∧
        HasDerivAt (deriv γ) (acceleration Γ (γ t) (deriv γ t)) t) := by
  constructor
  · intro h
    have hd (t : ℝ) (ht : t ∈ S) := (first_order_iff Γ γ δ t).mp (h t ht)
    have he : ∀ t ∈ S,δ t=deriv γ t := fun t ht ↦ (hd t ht).1.deriv.symm
    refine ⟨he,fun t ht ↦ ⟨(he t ht) ▸ (hd t ht).1,?_⟩⟩
    rw [← he t ht]
    exact (hd t ht).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hS.mem_nhds ht) (fun u hu ↦ (he u hu).symm))
  · rintro ⟨he,hg⟩ t ht
    apply (first_order_iff Γ γ δ t).mpr
    rw [he t ht]
    exact ⟨(hg t ht).1,(hg t ht).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hS.mem_nhds ht) (fun u hu ↦ he u hu))⟩

theorem exists_local_flow {Γ : Coordinates n → Fin n → Fin n → Fin n → ℝ}
    {U : Set (Coordinates n)} (hU : IsOpen U)
    (hΓ : ∀ k i j,ContDiffOn ℝ ∞ (fun x ↦ Γ x k i j) U)
    (z : Coordinates n × Coordinates n) (hz : z.1 ∈ U) :
    ∃ ε V φ,z ∈ V ∧ ANNS.LocalFlows.IsLocalFlow (spray Γ) (U ×ˢ univ) V ε φ ∧
      ContDiffOn ℝ ∞ (uncurry φ) (Ioo (-ε) ε ×ˢ V) := by
  obtain ⟨ε,V,φ,hzV,hφ,hsm,_,_⟩ := ANNS.ChapterI.corollary_4_19
    (hU.prod isOpen_univ) (spray_smooth hΓ) ⟨hz,mem_univ _⟩
  exact ⟨ε,V,φ,hzV,hφ,hsm⟩

end ANNS.GeodesicSprayCoordinates
