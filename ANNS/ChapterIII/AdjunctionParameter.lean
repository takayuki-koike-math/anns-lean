module

public import ANNS.ChapterIII.AdjunctionJets

/-! # ANNS III.2.145 and Exercise III.3(i). A hypersurface parameter is nonstationary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas KodairaEmbedding
open QuotientCoherence (germAt)
open IsLocalRing
variable {x : X} {U : Opens X}

open Module
theorem annihilates_germ (a : A.Pure 2) (z : LocalRing A.object x) :
    ∃ v : H (A.chart x).dim, v ≠ 0 ∧ (tangentJet (tangentCurve A x v) z).snd = 0 := by
  obtain ⟨D,hd,f,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  let r : A.Ring D := f
  let g : X → ℂ := Atlas.extend r
  let t := (nativeGrad A x g).toLinearMap
  have hn : ¬ Injective t := by
    intro hi
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    have he : (A.chart x).dim = 2 := a x
    simp [ComplexTangent.H,he] at hl
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hn)
  refine ⟨v,hz,?_⟩
  have hu : ∀ y : D, r.val y = g y.val := fun y => (Atlas.extend_eq r y).symm
  exact (jet_value v hd r (Atlas.section_good r hu hd) hu).trans (LinearMap.mem_ker.mp hv)

theorem regular_parameter (a : A.Pure 2) {g : X → ℂ} (hx : x ∈ U) (r : A.Ring U)
    (hg : A.Good g x) (h : ∀ z : U, r.val z = g z)
    (t : Fin 1 → LocalRing A.object x)
    (he : maximalIdeal (LocalRing A.object x) =
      Ideal.span (range t) ⊔ Ideal.span {germAt A.object hx r}) :
    nativeGrad A x g ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hz'⟩ := annihilates_germ a (t 0)
  apply hv
  apply tangent_zero v
  let c := tangentCurve A x v
  have hk (z : LocalRing A.object x) (hm : z ∈ maximalIdeal (LocalRing A.object x))
      (hd : (tangentJet c z).snd = 0) : z ∈ RingHom.ker (tangentJet c) := by
    apply RingHom.mem_ker.mpr
    exact TrivSqZeroExt.ext ((tangent_first c z).trans ((A.object.germValue_eq_zero x z).mpr hm)) hd
  rw [he]
  refine sup_le (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨j,rfl⟩
    apply hk
    · rw [he]
      exact Ideal.mem_sup_left (Ideal.subset_span (mem_range_self _))
    · rw [Subsingleton.elim j 0]
      exact hz'
  · rw [Ideal.span_singleton_le_iff_mem]
    apply hk
    · rw [he]
      exact Ideal.mem_sup_right (Ideal.subset_span (mem_singleton _))
    · rw [jet_value v hx r hg h,hz]
      rfl

theorem regular_grad (a : A.Pure 2) {g : X → ℂ} (hg : nativeGrad A x g ≠ 0) :
    grad a x g x ≠ 0 := by
  intro hz
  apply hg
  let Q (c : Chart X) := fderiv ℂ (g ∘ c.e.symm) (c.e x) = 0
  change Q (A.chart x)
  rw [← a.recenter]
  exact hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction