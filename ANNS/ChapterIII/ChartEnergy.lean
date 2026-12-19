module

public import ANNS.ChapterIII.ChartSupportedFactor

/-! # ANNS III.2.107. The weighted chart energy is bounded by the global L² norm -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

def energy (a : P.Inside ⊤) (u : Tests P p q) (z : H a.val.dim) : ℝ :=
  factor g a.val.e z * (point g h u.val u.val (a.val.e.symm z)).re

theorem energy_integral (u : Tests P p q) (hk : IsCompact K) (ha : K ⊆ a.val.base) :
    IntegrableOn (energy g h a u) (a.val.e '' K) ∧
      (∫ z in a.val.e '' K, energy g h a u z) ≤ ‖embed g h p q u‖ ^ 2 := by
  have hs : K ⊆ a.val.e.source := fun _ hx ↦ a.val.source (ha hx)
  let F := point g h u.val u.val
  let G := fun z ↦ (factor g a.val.e z : ℂ) * F (a.val.e.symm z)
  have hc : ContinuousOn G (a.val.e '' K) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (factor_smooth g a.val.admitted).continuousOn).mul
        ((point_continuous g h u.val u.val).comp_continuousOn
        a.val.e.continuousOn_symm)).mono fun _ hz ↦ (image_sub ha hz).1
  have hi : IntegrableOn G (a.val.e '' K) := hc.integrableOn_compact (image_compact hk ha)
  have he : energy g h a u = fun z ↦ (G z).re := by
    funext z
    simp only [G,F,energy,Complex.re_ofReal_mul]
  rw [he]
  refine ⟨hi.re,?_⟩
  have ho : ∫ x in K, F x ∂dV g = ∫ z in a.val.e '' K,G z := by
    rw [a.val.e.image_eq_target_inter_inv_preimage hs]
    exact integral_subset g a.val.admitted hk.measurableSet hs
      (point_continuous g h u.val u.val).stronglyMeasurable
  have ht : Integrable F (dV g) := point_integrable g h (Or.inl (test_compact u))
  rw [← embed_integral]
  change (∫ z in a.val.e '' K, RCLike.re (G z)) ≤ _
  rw [integral_re hi,← ho,← integral_re ht.integrableOn]
  exact setIntegral_le_integral ht.re
    (ae_of_all _ fun x ↦ (Complex.nonneg_iff.mp (point_ge g h u.val x)).1)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem lp_integral (u : L m) :
    Integrable (fun z ↦ ‖u z‖ ^ 2) ∧ (∫ z, ‖u z‖ ^ 2) = ‖u‖ ^ 2 := by
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) u u
  exact ⟨hi.re,integral_re hi⟩

theorem clip_bound (u : Tests P p q) (hk : IsCompact K) (ha : K ⊆ a.val.base)
    {f : H a.val.dim → ℂ} (hf : ChartFunction a K f)
    {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ z ∈ a.val.domain, a.val.e.symm z ∈ K → ‖f z‖ ^ 2 ≤ C * energy g h a u z) :
    ‖asLp (hf.toFactor hk ha)‖ ≤ Real.sqrt C * ‖embed g h p q u‖ := by
  obtain ⟨hi,hb⟩ := energy_integral g h u hk ha
  obtain ⟨hj,hd⟩ := lp_integral (asLp (hf.toFactor hk ha))
  have eq : (fun z ↦ ‖asLp (hf.toFactor hk ha) z‖ ^ 2) =ᵐ[MeasureTheory.volume]
      fun z ↦ ‖clip a f z‖ ^ 2 := (asLp_ae _).mono fun _ h ↦ congrArg (fun x ↦ ‖x‖^2) h
  have hz (z) (hz : z ∉ a.val.e '' K) : ‖clip a f z‖ ^ 2 = 0 := by rw [hf.zero_out hz]; simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hC,← hd,integral_congr_ae eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hC)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hj.congr eq).integrableOn (hi.const_mul _) (image_compact hk ha).measurableSet ?_
  rintro _ ⟨y,hy,rfl⟩
  have ht := a.val.to_domain (ha hy)
  rw [clip_in f ht]
  exact he _ ht (by rwa [a.val.e.left_inv (a.val.source (ha hy))])

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
