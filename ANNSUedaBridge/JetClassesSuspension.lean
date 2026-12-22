module

public import ANNSUedaBridge.JetClassesSmooth
public import ANNSUedaBridge.FormalModelExample
public import ANNSUeda.Suspension.FiniteCriterion

/-! # ANNS IV.8.5. All three alternatives for arbitrary elliptic suspensions. -/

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
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

theorem beta_iff_linearizable : S.scaled.Beta S.thin ↔ S.germ.Linearizable :=
  (S.proposition_4_7_2.1.trans S.proposition_4_7_2.2).symm

theorem infinite_unless_root (h : ¬ IsOfFinOrder S.μ) : InfiniteType S.center := by
  by_cases hu : ‖S.μ‖ = 1
  · exact S.infinite_of_aperiodic hu (fun n hn e =>
      h (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e⟩))
  have hb := S.beta_iff_linearizable.mpr (Koenigs.linearizable S.germ hu)
  exact ((System.beta_iff S.thin S.smooth S.compact S.scaled_order).mp hb).infinite.infiniteType

theorem alpha_iff_root :
    S.scaled.Alpha S.thin ↔ IsOfFinOrder S.μ ∧ ¬ S.germ.Periodic := by
  rw [System.alpha_iff S.thin S.smooth S.compact S.scaled_order]
  constructor
  · rintro ⟨n,hn⟩
    have ht := not_not.mp (fun h => hn.not_infinite (S.infinite_unless_root h))
    exact ⟨ht,(S.finite_iff_nonperiodic ht).mp
      ⟨n,hn,fun _ he => he.unique hn⟩⟩
  rintro ⟨ht,hn⟩
  exact ((S.finite_iff_nonperiodic ht).mpr hn).exists

theorem gamma_iff_rotation : S.scaled.Gamma S.thin ↔
    ‖S.μ‖ = 1 ∧ Aperiodic S.μ ∧ ¬ S.germ.Linearizable := by
  have e := System.formal_iff_infinite S.thin S.smooth S.compact S.scaled_order
  constructor
  · intro hg
    have hf := e.mp hg.1
    have hn := S.beta_iff_linearizable.not.mp hg.2
    have hu := not_not.mp (fun h => hn (Koenigs.linearizable S.germ h))
    refine ⟨hu,?_,hn⟩
    intro m hm he
    exact hn (S.germ.periodic_linearizes ((S.root_periodic_iff hm he).mpr hf))
  rintro ⟨hu,ha,hn⟩
  exact ⟨e.mpr (S.infinite_of_aperiodic hu ha),S.beta_iff_linearizable.not.mpr hn⟩

theorem CremerSuspension.gamma {S : Data} (h : S.CremerSuspension) :
    S.scaled.Gamma S.thin := S.gamma_iff_rotation.mpr ⟨h.unit,h.aperiodic,h.nonlinear⟩

end Data

end
end ANNS.ChapterIV.Suspension
