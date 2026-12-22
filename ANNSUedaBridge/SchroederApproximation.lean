module

public import ANNSUedaBridge.SmallCyclesExample

/-! # ANNS IV.7.3. One order of inverse linearization at an irrational multiplier. -/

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
variable (G : Germ) {n m : ℕ} {w c : ℂ}

/-- Normalized inverse linearizing coordinate through order n+1. -/
structure Approximation (G : Germ) (n : ℕ) where
  coord : Germ
  normalized : coord.multiplier = 1
  error : ℂ → ℂ
  contact : Jet.Contact (coord.e ∘ G.e) (fun w => G.multiplier * coord.e w) (n+2) error

def initial : G.Approximation 0 := by
  let hid : ∃ g : Germ, (g.e : ℂ → ℂ) = id :=
    represents analyticAt_id rfl (by simp)
  refine ⟨hid.choose,?_,dslope (dslope G.e 0) 0,?_⟩
  · simp [multiplier,hid.choose_spec]
  refine ⟨((G.regular _ G.zero).dslope 0).dslope 0,?_⟩
  filter_upwards with w
  simp only [hid.choose_spec,comp_apply,id_eq]
  have hw := Jet.slope G.e w
  rw [G.fixed,sub_zero] at hw
  have h := Jet.slope (dslope G.e 0) w
  rw [dslope_same] at h
  change G.e w - deriv G.e 0 * w = w^2 * dslope (dslope G.e 0) 0 w
  rw [← hw,pow_two,mul_assoc,h]
  ring

variable {G}
namespace Approximation
variable (B : G.Approximation n)

def adjust (c w : ℂ) := B.coord.e w + c * w^(n+2)

theorem adjust_analytic (c : ℂ) : AnalyticAt ℂ (B.adjust c) 0 :=
  (B.coord.regular _ B.coord.zero).add (analyticAt_const.mul (analyticAt_id.pow _))

theorem adjust_deriv (c : ℂ) : deriv (B.adjust c) 0 = 1 := by
  have h := (B.coord.regular _ B.coord.zero).differentiableAt.hasDerivAt
  have hd := (h.add (((hasDerivAt_id' (0:ℂ)).pow (n+2)).const_mul c)).deriv
  change deriv ((B.coord.e : ℂ → ℂ) + fun y : ℂ => c * y^(n+2)) 0 = 1
  simpa [pow_succ,show deriv B.coord.e 0 = 1 from B.normalized] using hd

theorem exists_adjustment (c : ℂ) : ∃ g : Germ, (g.e : ℂ → ℂ) = B.adjust c :=
  represents (B.adjust_analytic c) (by simp [adjust,B.coord.fixed])
    (by rw [B.adjust_deriv];exact one_ne_zero)

def correction : ℂ := -B.error 0 / (G.multiplier^(n+2) - G.multiplier)

def residue (c w : ℂ) := B.error w + c * (dslope G.e 0 w ^ (n+2) - G.multiplier)

theorem residue_analytic (c : ℂ) : AnalyticAt ℂ (B.residue c) 0 :=
  B.contact.1.add (analyticAt_const.mul
    ((((G.regular _ G.zero).dslope 0).pow _).sub analyticAt_const))

theorem residue_zero (ha : Aperiodic G.multiplier) : B.residue B.correction 0 = 0 := by
  have hn : G.multiplier^(n+2) - G.multiplier ≠ 0 := by
    rw [pow_succ]
    exact sub_ne_zero.mpr fun he => ha (n+1) (by omega)
      (mul_right_cancel₀ G.nonzero (he.trans (one_mul _).symm))
  unfold residue correction
  rw [dslope_same]
  change B.error 0 + -B.error 0 / _ * (G.multiplier^(n+2) - G.multiplier) = 0
  rw [div_mul_cancel₀ _ hn,add_neg_cancel]

end Approximation
end Germ

end
end ANNS.ChapterIV.Suspension
