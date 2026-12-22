module

public import ANNSUedaBridge.SchroederApproximation

/-! # ANNS IV.7.3. Compatible transverse coordinates to every order. -/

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
open ANNS.ChapterIII.SmallCycles
namespace Germ
variable {G : Germ} {n m : ℕ} {w c : ℂ}
namespace Approximation
variable (B : G.Approximation n) (ha : Aperiodic G.multiplier)

theorem adjust_error (c : ℂ) :
    Jet.Contact (B.adjust c ∘ G.e) (fun w => G.multiplier * B.adjust c w) (n+2)
      (B.residue c) := by
  refine ⟨B.residue_analytic c,?_⟩
  filter_upwards [B.contact.2] with w hw
  have ht : G.e w ^ (n+2) = w^(n+2) * dslope G.e 0 w ^ (n+2) := by
    rw [← mul_pow,Jet.slope,G.fixed,sub_zero]
  simp only [comp_apply] at hw
  simp only [comp_apply,adjust,residue,ht]
  linear_combination hw

def next (ha : Aperiodic G.multiplier) : G.Approximation (n+1) where
  coord := (B.exists_adjustment B.correction).choose
  normalized := by rw [multiplier,(B.exists_adjustment B.correction).choose_spec,B.adjust_deriv]
  error := dslope (B.residue B.correction) 0
  contact := by
    have he := (B.exists_adjustment B.correction).choose_spec
    rw [he]
    have h := B.adjust_error B.correction
    refine ⟨h.1.dslope 0,?_⟩
    filter_upwards [h.2] with w hw
    rw [hw,show n+1+2 = n+2+1 from rfl,pow_succ _ (n+2),mul_assoc,Jet.slope,
      B.residue_zero ha,sub_zero]

theorem next_eq (w : ℂ) :
    (B.next ha).coord.e w = B.coord.e w + B.correction * w^(n+2) :=
  congrFun (B.exists_adjustment B.correction).choose_spec w

end Approximation

variable (G) (ha : Aperiodic G.multiplier)

def tower (ha : Aperiodic G.multiplier) : (n : ℕ) → G.Approximation n
  | 0 => G.initial
  | n+1 => (tower ha n).next ha

theorem tower_zero : ((G.tower ha 0).coord.e : ℂ → ℂ) = id := by
  rw [tower]
  exact (show ∃ g : Germ,(g.e : ℂ → ℂ) = id from
    represents analyticAt_id rfl (by simp)).choose_spec

theorem tower_step (n : ℕ) (w : ℂ) :
    (G.tower ha (n+1)).coord.e w =
      (G.tower ha n).coord.e w + (G.tower ha n).correction * w^(n+2) := by
  rw [tower,Approximation.next_eq]

end Germ

end
end ANNS.ChapterIV.Suspension
