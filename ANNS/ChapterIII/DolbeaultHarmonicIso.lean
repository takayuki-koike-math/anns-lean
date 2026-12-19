module

public import ANNS.ChapterIII.DolbeaultDistributionRegular

/-! # ANNS III.2.120. The harmonic representative isomorphism for every compact Hermitian manifold -/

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

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)


open ANNS.NonnegativeCohomology

def harmonicToClass : harmonic g h p q →ₗ[ℂ] Dol P p q :=
  (classOf (P.dbar ⊤ p) (fun _ w ↦ P.dbar_square w) q).comp
    ((harmonic g h p q).subtype.codRestrict _ (harmonic_closed g h p q))

omit [MeasurableSpace X] [BorelSpace X] in
theorem harmonic_bijective : Bijective (harmonicToClass g h p q) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let C := FormTopology.canonical P
  let e := ((harmonicIdentification g h C p q).trans
    (FrechetHodge.harmonicIso (dolComplex g h C p) q
      (LaplaceChart.box_regular g h C p) (finite_complex g h C p))).trans (C.algebraic p q)
  exact e.bijective

def harmonicIso : harmonic g h p q ≃ₗ[ℂ] Dol P p q :=
  LinearEquiv.ofBijective _ (harmonic_bijective g h p q)

omit [MeasurableSpace X] [BorelSpace X]

theorem harmonicIso_class (v : harmonic g h p q) :
    harmonicIso g h p q v =
      classOf (P.dbar ⊤ p) (fun _ w ↦ P.dbar_square w) q
        ⟨v.val,harmonic_closed g h p q v⟩ := rfl

theorem unique_harmonic (u : Dol P p q) : ∃! v, harmonicToClass g h p q v = u :=
  ⟨(harmonicIso g h p q).symm u,(harmonicIso g h p q).apply_symm_apply u,
    fun _ h' ↦ (harmonic_bijective g h p q).1 (h'.trans
      ((harmonicIso g h p q).apply_symm_apply u).symm)⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
