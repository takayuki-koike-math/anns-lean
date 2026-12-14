module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Order

/-! # I.9.2 — the local ring inside the ring of germs at c
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.HolomorphicGerm

variable {c : ℂ} {f g : ℂ → ℂ}

/-- Holomorphic germs as an actual subring of mathlib germs. -/
def ringAt (c : ℂ) : Subring (Germ (𝓝 c) ℂ) where
  carrier := {a | ∃ f : ℂ → ℂ, AnalyticAt ℂ f c ∧ (f : Germ (𝓝 c) ℂ) = a}
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f + g,hf.add hg,Germ.coe_add _ _⟩
  zero_mem' := ⟨0,analyticAt_const,Germ.coe_zero⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,hf.neg,Germ.coe_neg _⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f * g,hf.mul hg,Germ.coe_mul _ _⟩
  one_mem' := ⟨1,analyticAt_const,Germ.coe_one⟩

abbrev O (c : ℂ) := ↥(ringAt c)

def germ (hf : AnalyticAt ℂ f c) : O c := ⟨f,f,hf,rfl⟩

theorem represent (a : O c) : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f c, germ hf = a := by
  obtain ⟨f,hf,he⟩ := a.property
  exact ⟨f,hf,Subtype.ext he⟩

theorem germ_eq (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    germ hf = germ hg ↔ f =ᶠ[𝓝 c] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem germ_zero : germ (f := (0 : ℂ → ℂ)) (c := c) analyticAt_const = 0 :=
  Subtype.ext Germ.coe_zero

theorem germ_one : germ (f := (1 : ℂ → ℂ)) (c := c) analyticAt_const = 1 :=
  Subtype.ext Germ.coe_one

theorem germ_add (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    germ (hf.add hg) = germ hf + germ hg := Subtype.ext (Germ.coe_add f g)

theorem germ_mul (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    germ (hf.mul hg) = germ hf * germ hg := Subtype.ext (Germ.coe_mul f g)

theorem germ_pow (hf : AnalyticAt ℂ f c) (m : ℕ) :
    germ (hf.pow m) = germ hf ^ m := Subtype.ext (Germ.coe_pow f m)

def w (c : ℂ) : O c := germ (f := fun z ↦ z - c) (analyticAt_id.sub analyticAt_const)

theorem germ_eq_zero (hf : AnalyticAt ℂ f c) :
    germ hf = 0 ↔ ∀ᶠ z in 𝓝 c, f z = 0 := by
  rw [← germ_zero,germ_eq]
  rfl

end ANNS.HolomorphicGerm
