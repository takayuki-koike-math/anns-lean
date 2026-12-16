module

public import Oka.Picard
public import Oka.Plate
public import Oka.FibreDivision

/-! A small regular integral kernel can be absorbed by analytic Picard iteration. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (P : PathData V) {p : V} {m f g : V → ℂ} {k l : V × ℂ → ℂ}

namespace PathData



variable {I J : Type} [Fintype I] [Fintype J] {U : Set V}
variable {N : J → I → V → ℂ} {F : J → V → ℂ} {K : I → J → V × ℂ → ℂ}

def op (N : J → I → V → ℂ) (K : I → J → V × ℂ → ℂ)
    (u : J → V → ℂ) (j : J) (p : V) :=
  ∑ i, N j i p * ∑ r, P.integrate (K i r) (u r) p

omit [FiniteDimensional ℂ V] in
theorem integral_diff {C ε : ℝ} (hε : 0 ≤ ε) (hk : ∀ t ∈ P.J,
    AnalyticAt ℂ k (p,(t:ℂ)) ∧ ‖k (p,t)‖ ≤ ε)
    (hf : P.along f p) (hg : P.along g p)
    (h : ∀ t ∈ P.J, ‖f (P.path p t) - g (P.path p t)‖ ≤ C) :
    ‖P.integrate k f p - P.integrate k g p‖ ≤ ε * C * |P.b-P.a| := by
  unfold integrate
  rw [← intervalIntegral.integral_sub (P.integrable (fun t ht => (hk t ht).1) hf)
    (P.integrable (fun t ht => (hk t ht).1) hg)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le P.le] at ht
  have ht' := Ioc_subset_Icc_self ht
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (hk _ ht').2 (h _ ht') (norm_nonneg _) hε

theorem solve (ho : IsOpen U) (hp : P.Stable U) (hf : Hol U F)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε) (hb : Bdd U F H)
    (hn : ∀ j i x, x ∈ U → AnalyticAt ℂ (N j i) x ∧ ‖N j i x‖ ≤ H)
    (hk : ∀ i j x, x ∈ U → ∀ t ∈ P.J, AnalyticAt ℂ (K i j) (x,(t:ℂ)) ∧
      ‖K i j (x,t)‖ ≤ ε)
    (hc : Fintype.card I * (H * (Fintype.card J * (ε * |P.b-P.a|))) ≤ 1/2) :
    ∃ b : J → V → ℂ, Hol U b ∧ ∀ j, ∀ x ∈ U, b j x + P.op N K b j x = F j x := by
  let T := fun u => F - P.op N K u
  have hh (u) (hu : Hol U u) : Hol U (T u) := by
    intro j x hx
    apply (hf j x hx).sub
    apply Second.analytic_sum _ (fun i x => N j i x * ∑ r, P.integrate (K i r) (u r) x)
    intro i _
    apply (hn j i x hx).1.mul
    apply Second.analytic_sum _ (fun r => P.integrate (K i r) (u r))
    exact fun r _ => P.int_hol (fun t ht => (hk i r x hx t ht).1)
      (fun t ht => hu r _ (hp x hx t ht))
  have ht : Bdd U (T 0) H := by
    intro j x hx
    simpa [T,op,integrate] using hb j x hx
  have hl (u v C) (hu : Hol U u) (hv : Hol U v) (hC : 0 ≤ C)
      (h : Bdd U (u-v) C) : Bdd U (T u - T v) (C/2) := by
    intro j x hx
    simp only [Pi.sub_apply,T,sub_sub_sub_cancel_left,op,← Finset.sum_sub_distrib]
    have hd (i : I) : ‖(∑ r, P.integrate (K i r) (v r) x) -
        ∑ r, P.integrate (K i r) (u r) x‖ ≤ Fintype.card J * (ε * C * |P.b-P.a|) := by
      rw [← Finset.sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      have hi (r : J) : ‖P.integrate (K i r) (v r) x - P.integrate (K i r) (u r) x‖ ≤
          ε * C * |P.b-P.a| := by
        rw [norm_sub_rev]
        exact P.integral_diff hε (hk i r x hx)
          (fun t ht => hu r _ (hp _ hx _ ht)) (fun t ht => hv r _ (hp _ hx _ ht))
          (fun t ht => h r _ (hp _ hx _ ht))
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => hi r)
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : I, H * (Fintype.card J * (ε * C * |P.b-P.a|)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub,norm_mul]
        exact mul_le_mul (hn j i x hx).2 (hd i) (norm_nonneg _) hH
      _ = Fintype.card I * (H * (Fintype.card J * (ε * |P.b-P.a|))) * C := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      _ ≤ _ := by simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right hc hC
  obtain ⟨b,ha,he⟩ := picard ho T hh ⟨H,hH,ht⟩ hl
  exact ⟨b,ha,fun j _ hx => eq_sub_iff_add_eq.mp (he j hx)⟩

end PathData

end Oka.Cartan
