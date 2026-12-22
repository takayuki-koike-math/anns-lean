module

public import ANNS.ChapterIII.DolbeaultHodgeSymmetry

/-! # ANNS III.2.126. Dimensions of the Hodge pieces and conjugation symmetry -/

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


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open Dolbeault

def number (A : Atlas X) (p q : ℕ) := Module.finrank ℂ (Dol (ProductBundle.bundle A 1) p q)
def betti (A : Atlas X) (k : ℕ) :=
  Module.finrank ℂ (Group (IsUnitaryFlat.trivial A 1) k)

variable [T2Space X] [CompactSpace X]

include g h in
theorem finite_piece (p q : ℕ) : FiniteDimensional ℂ (Dol P p q) := by
  let := finite_harmonic g h p q
  exact Module.Finite.of_surjective (harmonicIso g h p q).toLinearMap (harmonicIso g h p q).surjective

theorem twisted_sum (hg : g.Kahler) (k : ℕ) : Module.finrank ℂ (Group u k) =
    ∑ i ∈ Finset.range (k+1), Module.finrank ℂ (Dol P i (k-i)) := by
  let : ∀ i : Fin (k+1), FiniteDimensional ℂ (Dol P i.val (k-i.val)) :=
    fun i ↦ finite_piece g u.metric _ _
  rw [← (decomposition g u hg k).finrank_eq]
  exact (Module.finrank_pi_fintype ℂ (M := fun i : Fin (k+1) ↦ Dol P i.val (k-i.val))).trans
    (Fin.sum_univ_eq_sum_range (fun i ↦ Module.finrank ℂ (Dol P i (k-i))) (k+1))

theorem hodge_sum (hg : g.Kahler) (k : ℕ) : betti A k =
    ∑ i ∈ Finset.range (k+1), number A i (k-i) :=
  twisted_sum g (IsUnitaryFlat.trivial A 1) hg k

theorem number_symmetry (hg : g.Kahler) (p q : ℕ) : number A p q = number A q p := by
  let e := scalarSymmetry g hg p q
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
    (Function.Involutive.bijective (fun z ↦ star_star z)) (fun c v ↦ e.map_smulₛₗ c v))

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
