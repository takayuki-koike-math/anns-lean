module

public import ANNSUedaBridge.SmallCyclesLimit

/-! # ANNS IV.7.4. The analytic obstructions and compact leaves for polynomial suspensions. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
variable {x y : S.Surface} {b u v : ℂ}

theorem non_torsion (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) : ¬ Torsion S.smooth S.compact := by
  rw [S.finite_order_iff hu,isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n,hn,he⟩
  exact ha _ hn he

/-- Analytic and geometric conclusions, with the actual suspension and comparison line. -/
structure CremerSuspension : Prop where
  unit : ‖S.μ‖ = 1
  aperiodic : Aperiodic S.μ
  unitary : Unitary S.smooth S.compact
  non_torsion : ¬ Torsion S.smooth S.compact
  compact_leaves : ∃ c, S.Accumulating c
  nonlinear : ¬ S.germ.Linearizable
  nontrivial : ¬ S.comparison.TrivialNear S.center
  no_tube : ¬ S.Tubular
  not_semipositive : ¬ S.Semipositive
  no_basis : ¬ S.PseudoconvexBasis

theorem cremer_suspension (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
    {c : ℕ → ℂ} (hc : Small S.f c) : S.CremerSuspension := by
  have hn := hc.obstructs S.germ ha EventuallyEq.rfl
  obtain ⟨hs,_,_,ht,hp,hb⟩ := S.non_linearizable_obstructions hn
  exact ⟨hu,ha,S.unitary hu,S.non_torsion hu ha,accumulating hc,hn,hp,ht,hs,hb⟩

variable {τ : ℂ} {θ : Angles} {d : ℕ}

theorem polynomial_suspension (hτ : 0 < τ.im) (hθ : θ ∈ universal)
    {P : Polynomial ℂ} (hp : Normalized P d (rot θ)) :
    ∃ S : Data, S.τ = τ ∧ S.μ = rot θ ∧ (S.f : ℂ → ℂ) = value P ∧ S.CremerSuspension := by
  obtain ⟨G,he,hm⟩ := hp.germ (rot_norm _)
  obtain ⟨⟨c,hc⟩,_⟩ := universal_polynomials hθ hp
  refine ⟨⟨τ,hτ,G⟩,rfl,hm,he,cremer_suspension _ ?_ ?_ (c := c) ?_⟩
  · exact (congrArg norm hm).trans (rot_norm _)
  · change Aperiodic G.multiplier
    rw [hm]
    exact hθ.1
  change Small G.e c
  rwa [he]

theorem quadratic_suspension (hτ : 0 < τ.im) (hθ : θ ∈ universal) :
    ∃ S : Data, S.τ = τ ∧ S.μ = rot θ ∧ (∀ w, S.f w = rot θ*w + w^2) ∧
      S.CremerSuspension := by
  obtain ⟨S,he,hm,hf,hc⟩ := polynomial_suspension hτ hθ (normalized_quadratic _)
  exact ⟨S,he,hm,fun w => (congrFun hf w).trans (quadratic_eval _ _),hc⟩

end Data

end
end ANNS.ChapterIV.Suspension
