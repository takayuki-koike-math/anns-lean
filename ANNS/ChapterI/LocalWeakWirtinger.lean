module

public import ANNS.ChapterI.CutoffWirtingerRegularity
public import ANNS.ChapterI.LocalLp

/-! # I.8.39: weak d-bar data on an open set

Local weak derivatives are specified by integrals against compactly supported
smooth test functions. The definition uses the actual coordinate d-bar and
does not require global L2 representatives or separate real derivatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution LineDeriv
open scoped SchwartzMap

namespace ANNS.LocalWeakWirtinger
open WeakWirtinger

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def HasDbarOn {n : ℕ} (U : Set (Space n)) (f g : Space n → F) (j : Fin n) : Prop :=
  ∀ φ : 𝓢(Space n,ℂ),HasCompactSupport (φ : Space n → ℂ) →
    tsupport (φ : Space n → ℂ) ⊆ U →
      ∫ x,φ x • g x = -∫ x,WirtingerEnergy.dbar j φ x • f x

omit [CompleteSpace F] in
theorem HasDbarOn.mono {n : ℕ} {U V : Set (Space n)} {f g : Space n → F}
    {j : Fin n} (h : HasDbarOn V f g j) (hUV : U ⊆ V) : HasDbarOn U f g j :=
  fun φ hc hs ↦ h φ hc (hs.trans hUV)

omit [CompleteSpace F] in
theorem dbar_test {n : ℕ} (j : Fin n) (T : 𝓢'(Space n,F)) (φ : 𝓢(Space n,ℂ)) :
    WirtingerSobolev.dbar j T φ = -T (WirtingerEnergy.dbar j φ) := by
  simp only [WirtingerSobolev.dbar,WirtingerEnergy.dbar,smul_apply,add_apply,
    lineDerivOp_apply_apply,map_smul,map_add,map_neg]
  module

theorem dbar_zero_off_support {n : ℕ} (j : Fin n) (φ : 𝓢(Space n,ℂ))
    {x : Space n} (hx : x ∉ tsupport (φ : Space n → ℂ)) : WirtingerEnergy.dbar j φ x=0 := by
  simp only [WirtingerEnergy.dbar,smul_apply,add_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv,fderiv_of_notMem_tsupport ℝ hx,
    zero_apply,smul_zero,add_zero]

theorem dbar_tsupport {n : ℕ} (j : Fin n) (φ : 𝓢(Space n,ℂ)) :
    tsupport (WirtingerEnergy.dbar j φ : Space n → ℂ) ⊆ tsupport (φ : Space n → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (dbar_zero_off_support j φ h)

theorem product_tsupport {n : ℕ} (a φ : 𝓢(Space n,ℂ)) :
    tsupport (SchwartzMap.smulLeftCLM ℂ a φ : Space n → ℂ) ⊆ tsupport (a : Space n → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply subset_closure
  intro ha
  exact hx (by simp [SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth,ha])

theorem product_compact {n : ℕ} (a φ : 𝓢(Space n,ℂ))
    (ha : HasCompactSupport (a : Space n → ℂ)) :
    HasCompactSupport (SchwartzMap.smulLeftCLM ℂ a φ : Space n → ℂ) :=
  ha.of_isClosed_subset (isClosed_tsupport _) (product_tsupport a φ)

end ANNS.LocalWeakWirtinger
