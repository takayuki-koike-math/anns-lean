module

public import ANNS.ChapterIII.NadelBergman
public import ANNS.ChapterIII.NadelPole

/-! # ANNS III.2.134. Local and global weighted estimates for the corrected function -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {φ : X → EReal} {f g : X → ℂ}

def FiniteMass (μ : Measure X) (φ : X → EReal) (f : X → ℂ) : Prop :=
  (∫⁻ y, density f φ y ∂μ) < ⊤

theorem FiniteMass.congr (h : FiniteMass μ φ f) (he : f =ᵐ[μ] g) : FiniteMass μ φ g := by
  have he' : density g φ =ᵐ[μ] density f φ := by
    filter_upwards [he] with y hy
    rw [density, density, hy]
  unfold FiniteMass
  rwa [lintegral_congr_ae he']

theorem FiniteMass.sub (hf : FiniteMass μ φ f) (hg : FiniteMass μ φ g)
    (hφ : Admissible μ φ) (hm : AEMeasurable f μ) : FiniteMass μ φ (f - g) := by
  have ht : AEMeasurable (density f φ) μ :=
    (hm.norm.pow_const 2).ennreal_ofReal.mul hφ
  rw [sub_eq_add_neg]
  apply finite_domination (C := 2) (G := fun y ↦ density f φ y + density (-g) φ y) _
    (Eventually.of_forall (density_add φ f (-g)))
  rw [lintegral_add_left' ht]
  refine ENNReal.add_lt_top.mpr ⟨hf,?_⟩
  have e : density (-g) φ = density g φ := by
    ext y
    simp [density]
  rwa [e]

theorem FiniteMass.weaken {u : X → ℝ} {C : ℝ}
    (h : FiniteMass μ (fun y ↦ φ y + (u y : EReal)) f)
    (hu : ∀ᵐ y ∂μ, u y ≤ C) : FiniteMass μ φ f := by
  apply finite_domination (C := Real.exp C) h
  filter_upwards [hu] with y hy
  rw [density, density, mul_left_comm, ← EReal.exp_coe, ← EReal.exp_add]
  apply mul_le_mul_right
  apply EReal.exp_monotone
  rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    sub_eq_add_neg,add_left_comm,← EReal.coe_neg,← EReal.coe_add]
  have h0 : (0 : EReal) ≤ ((C + -u y : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by linarith)
  exact le_add_of_nonneg_right h0

variable [TopologicalSpace X] {x : X} {U : Opens X}

theorem FiniteMass.near (hf : FiniteMass μ φ f) (x : X) : Near μ φ f x :=
  ⟨⊤,trivial,by rw [show ((⊤ : Opens X) : Set X) = univ from rfl,Measure.restrict_univ]; exact hf⟩

theorem Near.congr_ae (hf : Near μ φ f x) (hx : x ∈ U)
    (he : f =ᵐ[μ.restrict (U : Set X)] g) : Near μ φ g x := by
  obtain ⟨V,hv,h⟩ := hf
  let S : Set X := (U ⊓ V : Opens X)
  have hs : FiniteMass (μ.restrict S) φ f :=
    lt_of_le_of_lt (lintegral_mono_set (show S ⊆ V from inter_subset_right)) h
  exact ⟨U ⊓ V,⟨hx,hv⟩,hs.congr
    (he.filter_mono (ae_mono (Measure.restrict_mono (show S ⊆ U from inter_subset_left) le_rfl)))⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
