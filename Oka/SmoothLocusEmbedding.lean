module

public import Oka.SmoothLocusFirstOrder
public import Oka.SmoothLocusCriterion
public import Oka.PrincipalPartsStructure

/-! Analyticity of every jumping locus of the intrinsic embedding dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {x : X} {y : Y} {m : ℕ}

open IsLocalRing LocalRank Forster.First

theorem ring_jet (x : X) (d : ℕ) :
    let _ := (X.scalarAt x).toAlgebra
    ringLength X.T X.scalars x d =
      Module.finrank ℂ (X.LocalRing x ⧸ maximalIdeal (X.LocalRing x) ^ d) := by
  let _ := (X.scalarAt x).toAlgebra
  change Module.finrank ℂ (X.LocalRing x ⧸ StalkRing.maximal X.T x ^ d) = _
  rw [StalkRing.maximal_eq X.T X.atlas]

theorem ring_jet_finite (x : X) (k : ℕ) :
    let _ := (X.scalarAt x).toAlgebra
    FiniteDimensional ℂ (X.LocalRing x ⧸ maximalIdeal (X.LocalRing x) ^ k) := by
  let _ := (X.scalarAt x).toAlgebra
  rw [← StalkRing.maximal_eq X.T X.atlas]
  exact ring_finite X.T X.scalars x X.atlas (RingHom.ext X.reduce_constant) k

theorem zeroth (x : X) : ringLength X.T X.scalars x 1 = 1 :=
  (congrFun (PrincipalParts.structure_eq x) 0).symm.trans
    ((first X.T X.scalars (unit X) x).trans (PrincipalParts.one_at x))

theorem residue_one (x : X) :
    let _ := (X.scalarAt x).toAlgebra
    Module.finrank ℂ (X.LocalRing x ⧸ maximalIdeal (X.LocalRing x)) = 1 := by
  let _ := (X.scalarAt x).toAlgebra
  have b := ring_jet x 1
  rw [pow_one,zeroth] at b
  exact b.symm

theorem first_jet (x : X) : PrincipalParts.ring x 1 = 1 + embeddingDimension x := by
  let _ := (X.scalarAt x).toAlgebra
  let _ := ring_jet_finite x 2
  rw [PrincipalParts.ring,ring_jet,dimension_cotangent]
  exact first_order (maximalIdeal (X.LocalRing x)) (residue_one x)

theorem embedding_analytic (X : AnalyticSpace) (d : ℕ) :
    AnalyticSubset X.A {x | d ≤ embeddingDimension x} := by
  have h := PrincipalParts.analytic_absolute (X := X) (M := unit X) X.coherent 1 (1+d)
  have e : PrincipalParts.absoluteLength (unit X) = PrincipalParts.ring (X := X) :=
    funext PrincipalParts.structure_eq
  rw [e] at h
  simpa only [first_jet,add_le_add_iff_left] using h
end Oka.Grauert.AnalyticSpace.SmoothLocus
