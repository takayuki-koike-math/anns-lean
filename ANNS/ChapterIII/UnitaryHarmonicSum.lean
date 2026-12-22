module

public import ANNS.ChapterIII.TotalBidegrees
public import ANNS.ChapterIII.DolbeaultHilbertComplex

/-! # ANNS III.2.124. Harmonicity of a total form is equivalent to harmonicity of every component -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


def totalHarmonic (k : ℕ) : Submodule ℂ (P.MixedForm ⊤) :=
  totalFormsE P ⊤ k ⊓ (totalLaplace g h ⊤).ker

theorem box_assemble (v : Pieces P U k) :
    box g h U (assemble P U k v) =
      assemble P U k (fun i ↦ laplace g h U i.val (k-i.val) (v i)) := by
  change box g h U (∑ i, P.asMixed U i.val (k-i.val) (v i)) = _
  rw [map_sum]
  rfl

theorem total_zero_iff (hg : g.Kahler) (v : P.MixedForm U) :
    totalLaplace g u.metric U v = 0 ↔ box g u.metric U v = 0 := by
  rw [(formula_188 g u hg U).1,LinearMap.smul_apply,smul_eq_zero]
  simp only [OfNat.ofNat_ne_zero,false_or]

theorem harmonic_sum_iff (hg : g.Kahler) (v : Pieces P ⊤ k) :
    assemble P ⊤ k v ∈ totalHarmonic g u.metric k ↔
      ∀ i, v i ∈ harmonic g u.metric i.val (k-i.val) := by
  change assemble P ⊤ k v ∈ totalFormsE P ⊤ k ∧ totalLaplace g u.metric ⊤ (assemble P ⊤ k v) = 0 ↔ _
  rw [and_iff_right (assemble_mem v),total_zero_iff g u hg,box_assemble,
    ← map_zero (assemble P ⊤ k),assemble_injective.eq_iff]
  exact funext_iff

abbrev HarmonicPieces (k : ℕ) := ∀ i : Fin (k+1), ↥(harmonic g h i.val (k-i.val))

def forgetHarmonic (k : ℕ) : HarmonicPieces g h k →ₗ[ℂ] Pieces P ⊤ k where
  toFun v i := (v i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map from the finite product (equivalently the finite direct sum)
is the ordinary sum of smooth forms. No dimension cutoff required. -/
def harmonicSum (hg : g.Kahler) (k : ℕ) :
    HarmonicPieces g u.metric k ≃ₗ[ℂ] totalHarmonic g u.metric k :=
  LinearEquiv.ofBijective (((assemble P ⊤ k) ∘ₗ (forgetHarmonic g u.metric k)).codRestrict _
    fun v ↦ (harmonic_sum_iff g u hg _).mpr fun i ↦ (v i).property) (by
      constructor
      · intro v w e
        have e' : forgetHarmonic g u.metric k v = forgetHarmonic g u.metric k w :=
          assemble_injective (congrArg Subtype.val e)
        exact funext fun i ↦ Subtype.ext (congrFun e' i)
      · intro v
        have hv := v.property
        have e := assemble_decompose hv.1
        have a := (harmonic_sum_iff g u hg (totalComponents hv.1)).mp (e.symm ▸ hv)
        exact ⟨fun i ↦ ⟨_,a i⟩,Subtype.ext e⟩)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
