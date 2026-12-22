module

public import ANNSUedaBridge.FormalModelNormalization

/-! # ANNS IV.7.4. Formally linear, analytically non-linearizable elliptic suspensions. -/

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
open ANNS.ChapterIII.SmallCycles SmoothCurve
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

open AnalyticPicard

/-- Even an analytic map of pairs admitting a left inverse would suffice
for linearization. No marking or preservation of the foliation is required. -/
theorem CremerSuspension.no_analytic_retract {S : Data} (h : S.CremerSuspension)
    (F : S.Surface → S.model.Surface) (G : S.model.Surface → S.Surface) :
    IsEmpty (PairMap S.center S.model.center F G) :=
  ⟨fun H => h.nonlinear (S.linearizable_of_left_inverse h.unit H)⟩

/-- IV.7.4, including the identity on the center and the analytic Picard obstruction.
The compact curves, non-torsion and non-existence of a tubular neighborhood are
fields of the same Cremer suspension. -/
structure FormalExample : Prop extends S.CremerSuspension where
  formal : ∃ T : TowerIso S.center S.model.center, T.base = S.centerEquiv
  infinite : InfiniteType S.center
  formal_line : S.comparison.formalClass S.scaled.covers = 1
  kernel_element : S.comparisonClass ∈ (rho S.center).ker
  nonzero : S.comparisonClass ≠ 1
  failure : ¬ Injective (rho S.center)

theorem CremerSuspension.formalExample {S : Data} (h : S.CremerSuspension) :
    S.FormalExample :=
  ⟨h,⟨S.formalIso h.unit h.aperiodic,rfl⟩,S.infinite_of_aperiodic h.unit h.aperiodic,
    S.formal_trivial h.unit h.aperiodic,h.kernel_witness.1,h.kernel_witness.2.1,
    h.kernel_witness.2.2⟩

variable {τ : ℂ} {θ : Angles} {d : ℕ}

theorem remark_4_7_4 (hτ : 0 < τ.im) (hθ : θ ∈ universal)
    {P : Polynomial ℂ} (hp : Normalized P d (rot θ)) :
    ∃ S : Data, S.τ = τ ∧ S.μ = rot θ ∧ (S.f : ℂ → ℂ) = value P ∧ S.FormalExample := by
  obtain ⟨S,e,h,f,c⟩ := polynomial_suspension hτ hθ hp
  exact ⟨S,e,h,f,c.formalExample⟩

theorem quadratic_formal (hτ : 0 < τ.im) (hθ : θ ∈ universal) :
    ∃ S : Data, S.τ = τ ∧ S.μ = rot θ ∧ (∀ w, S.f w = rot θ*w + w^2) ∧
      S.FormalExample := by
  obtain ⟨S,e,h,f,c⟩ := quadratic_suspension hτ hθ
  exact ⟨S,e,h,f,c.formalExample⟩

end Data

end
end ANNS.ChapterIV.Suspension
