module

public import ANNS.ChapterIII.UnitaryConjugateHarmonic
public import ANNS.ChapterIII.HodgeKernelEnergy
public import ANNS.ChapterIII.CompactHarmonicForms

/-! # ANNS III.2.124. Proposition III.2.124 and scalar Hodge symmetry -/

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


open IsUnitaryFlat

def conjugateDual (hg : g.Kahler) (p q : ℕ) :
    harmonic g u.metric p q ≃ₗ⋆[ℂ] harmonic g u.dual.metric q p :=
  (Partners.evaluation P).conjugateHarmonic g u u.dual hg p q

def conjugateScalar (hg : g.Kahler) (p q : ℕ) :
    harmonic g (IsUnitaryFlat.trivial A 1).metric p q ≃ₗ⋆[ℂ]
      harmonic g (IsUnitaryFlat.trivial A 1).metric q p :=
  (scalarPartners A).conjugateHarmonic g _ _ hg p q

variable [T2Space X] [CompactSpace X]

theorem finite_total_harmonic (hg : g.Kahler) (k : ℕ) :
    FiniteDimensional ℂ (totalHarmonic g u.metric k) := by
  let : ∀ i : Fin (k+1), FiniteDimensional ℂ (harmonic g u.metric i.val (k-i.val)) :=
    fun _ ↦ finite_harmonic g u.metric _ _
  let e := harmonicSum g u hg k
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem proposition_2_124 (hg : g.Kahler) (k p q : ℕ) :
    totalLaplace g u.metric ⊤ = (2 : ℂ) • box g u.metric ⊤ ∧
    totalLaplace g u.metric ⊤ = (2 : ℂ) • boxPrime g u.metric ⊤ ∧
    FiniteDimensional ℂ (totalHarmonic g u.metric k) ∧
    Nonempty (HarmonicPieces g u.metric k ≃ₗ[ℂ] totalHarmonic g u.metric k) ∧
    Nonempty (harmonic g u.metric p q ≃ₗ⋆[ℂ] harmonic g u.dual.metric q p) ∧
    Nonempty (harmonic g (IsUnitaryFlat.trivial A 1).metric p q ≃ₗ⋆[ℂ]
      harmonic g (IsUnitaryFlat.trivial A 1).metric q p) :=
  ⟨(formula_188 g u hg ⊤).1,(formula_188 g u hg ⊤).2,finite_total_harmonic g u hg k,
    ⟨harmonicSum g u hg k⟩,⟨conjugateDual g u hg p q⟩,⟨conjugateScalar g hg p q⟩⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
