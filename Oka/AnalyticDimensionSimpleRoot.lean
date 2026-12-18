module

public import Oka.AnalyticDimensionChart
public import Oka.ChartMaps

/-! A simple root of an analytic polynomial family is locally the graph of a single analytic function. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm Weak
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

open Polynomial
variable [FiniteDimensional ℂ B] {n : ℕ} {q : B × ℂ} {c : Fin (n+1) → B → ℂ}

theorem simple_graph (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1) (hq : q ∈ hypersurface c)
    (hb : branch c q.1 ≠ 0) :
    ∃ b : B → ℂ, AnalyticAt ℂ b q.1 ∧ ∀ᶠ z in 𝓝 q, z ∈ hypersurface c ↔ b z.1 = z.2 := by
  obtain ⟨D,H,hm,h0,hd,hu,he⟩ := local_factor ht hc hq
  have hsep := (branch_ne ht q.1).mp hb
  rw [he.self_of_nhds,model_center q D h0] at hsep
  have hd1 : D.natDegree = 1 := by
    by_contra hn
    have hsq : ((X-C q.2)*(X-C q.2)).Separable := by
      rw [← pow_two]
      exact hsep.of_mul_left.of_dvd (pow_dvd_pow _ (by omega))
    exact not_isUnit_X_sub_C q.2 (hsq.isCoprime.isUnit_of_dvd (dvd_refl _))
  let u := fun x => coefficientFunction D (x-q.1) 0
  have a : AnalyticAt ℂ u q.1 :=
    (D.coeff 0).representative_analytic.comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self _)
  refine ⟨fun x => q.2 - u x,analyticAt_const.sub a,?_⟩
  have h : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  filter_upwards [hu,h.eventually he,h.eventually (top_near q D hm)] with z hz he' hr
  rw [hd1] at hr
  have e : (model q D z.1).eval z.2 = u z.1 + (z.2 - q.2) := by
    simp [model,hd1,coefficientPolynomial,hr,u]
  change (model q H z.1).eval z.2 ≠ 0 at hz
  change (family c z.1).eval z.2 = 0 ↔ _
  rw [he',eval_mul,mul_eq_zero,or_iff_left hz,e]
  constructor <;> intro t <;> linear_combination -t

theorem simple_inverse (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1) (hq : q ∈ hypersurface c)
    (hb : branch c q.1 ≠ 0) :
    ∃ u : B → B × ℂ, AnalyticAt ℂ u q.1 ∧ u q.1 = q ∧
      (∀ᶠ z in 𝓝 q, z ∈ hypersurface c → u z.1 = z) ∧
      ∀ᶠ x in 𝓝 q.1, u x ∈ hypersurface c ∧ (u x).1 = x := by
  obtain ⟨b,k,l⟩ := simple_graph ht hc hq hb
  let u : B → B × ℂ := fun x => (x,b x)
  have h : AnalyticAt ℂ u q.1 := analyticAt_id.prod k
  have e : u q.1 = q := Prod.ext rfl (l.self_of_nhds.mp hq)
  refine ⟨u,h,e,l.mono (fun _ t h => Prod.ext rfl (t.mp h)),?_⟩
  have t := h.continuousAt.tendsto
  rw [e] at t
  exact (t.eventually l).mono fun _ w => ⟨w.mpr rfl,rfl⟩
end Oka.Grauert.AnalyticDimension
