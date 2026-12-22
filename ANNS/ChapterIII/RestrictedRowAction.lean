module

public import ANNS.ChapterIII.RationalLelongLevels
public import ANNS.ChapterIII.TestExtensionMap

/-! # ANNS III.2.103. Row testing commutes with restriction by zero extension -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Bidegree
open scoped TensorProduct
variable {Ω Ω' : Opens (H n)}

theorem rowTest_const (M : Matrix (Fin p) (Fin n) ℂ) (φ : Bidegree.Test Ω) :
    rowTest (A := fun _ ↦ M) (fun _ _ ↦ contDiffOn_const) φ =
      φ ⊗ₜ[ℂ] test M := by
  apply includeForm_injective
  apply evaluate_ext
  intro y hy
  rw [rowTest_apply _ _ hy,includeForm_pure]
  rfl

theorem rowAction_restrict (i : Ω' ≤ Ω) (β : H n ≃L[ℂ] ℂ × H p)
    (S : CoeffCurrent Ω) (φ : Bidegree.Test Ω') :
    rowAction β (PotentialCurrent.restrict i S) φ =
      rowAction β S (TestFunction.monoCLM ℂ φ) := by
  rw [rowAction,rowAction,rowTest_const,rowTest_const,Restriction.restrict_action,
    Restriction.push,TensorProduct.map_tmul]
  rfl

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
