module

public import ANNS.ChapterIII.LocalCurrentCoefficients

/-! # ANNS III.2.119. Integrating the L² mass of a section in any bundle display -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

variable (a : P.Inside ⊤)

omit [T2Space X] in
theorem display_integral {F : X → ℝ} (hi : Integrable F (dV g)) :
    (∫ z in (a.val.domain : Set _),factor g a.val.e z * F (a.val.e.symm z)) =
      ∫ x in (a.val.base : Set X),F x ∂dV g := by
  have hs := a.val.domain.isOpen.measurableSet
  have ht : (a.val.domain : Set _) ⊆ a.val.e.target := fun _ hz ↦ hz.1
  have hf := ((factor_smooth g a.val.admitted).continuousOn.mono ht).aemeasurable
    (μ := MeasureTheory.volume) hs
  have he : Integrable F ((dV g).restrict (a.val.base : Set X)) := hi.integrableOn
  rw [volume_on_display g a.val] at he ⊢
  rw [integral_map ((a.val.e.continuousOn_symm.mono ht).aemeasurable hs)
    he.aestronglyMeasurable,HodgeVolume.weighted,restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
      (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  simp only [ENNReal.toReal_ofReal (factor_pos g a.val.admitted (ht hz)).le,
    smul_eq_mul]

theorem display_bound (p q : ℕ) {S : Set (H a.val.dim)}
    (hs : IsCompact S) (he : S ⊆ a.val.domain) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (u : L2Forms g h p q) (f : ∀ x,Fibre g h p q x), Represents g h u f →
      ∀ i : Slot a.val.dim r p q,
        (∫ z in S, ‖fieldCoeff g h a f i z‖ ^ 2) ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C,hc,hC⟩ := field_coeff_bound g h a p q hs he
  refine ⟨C,hc,fun u f hu i ↦ ?_⟩
  let e z := factor g a.val.e z * ‖f (a.val.e.symm z)‖ ^ 2
  have hi : IntegrableOn e (a.val.domain : Set _) MeasureTheory.volume :=
    energy_in_chart g a (hu.square g h).1
  have hn : 0 ≤ᵐ[MeasureTheory.volume.restrict (a.val.domain : Set _)] e := by
    filter_upwards [ae_restrict_mem a.val.domain.isOpen.measurableSet] with z hz
    exact mul_nonneg (factor_pos g a.val.admitted hz.1).le (sq_nonneg _)
  have hmem := hu.coefficient_L2 g h a i hs he
  have hh := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  refine le_trans (integral_mono_ae hh
    ((hi.mono_set he).const_mul C) ?_) ?_
  · filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
    exact hC z hz f i
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (setIntegral_mono_set hi hn (Eventually.of_forall he)).trans ?_
  unfold e
  rw [display_integral g a (hu.square g h).1,← (hu.square g h).2]
  exact setIntegral_le_integral (hu.square g h).1 (ae_of_all _ fun _ ↦ sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
