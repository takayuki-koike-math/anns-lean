module

public import ANNS.ChapterIII.NadelApply113
public import ANNS.ChapterIII.CanonicalWeightFormula

/-! # ANNS III.2.134. Reading the canonical coefficient of a Hilbert-space fibre -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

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

open LocalDolbeault WithLp DisplayProbe.ChernPart


open Positivity

def canonicalSlot (m : ℕ) : Slot m 1 m 0 := (0,fullIndex m,emptyIndex m)

theorem coord_canonical (v : H 1) (m : ℕ) :
    coord (canonicalSlot m) (topVector v m) = v 0 := by
  change (exteriorBasis m).repr (v 0 • dzStar m) (code (fullIndex m) (emptyIndex m)) = _
  rw [← canonical_blade (fullIndex m) (emptyIndex m),map_smul]
  change (v 0 • (exteriorBasis m).repr
    (exteriorBasis m (code (fullIndex m) (emptyIndex m)))) _ = _
  simp

variable (a : P.Inside ⊤)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem canonical_coefficient (z : a.val.domain)
    (v : Fibre g h a.val.dim 0 (a.val.e.symm z)) :
    ((a.val.baseMetric g).m z).det.re * ‖v‖ ^ 2 =
      ‖coefficientAt g h a (canonicalSlot a.val.dim) z v‖ ^ 2 *
        Real.exp (-h.weight a.val (a.val.e.symm z)) := by
  obtain ⟨t,rfl⟩ := atFibre_onto g h a.val.dim 0 _ v
  obtain ⟨u,hu⟩ := top_vector_exists (u := values t.val a z)
    (fun i ↦ evaluate_type (test_degree t _ a.property i) z.property)
  have he := formula_182_line_form g h a z u hu
  have hd : ((((a.val.baseMetric g).m z).det.re : ℝ) : ℂ) = ((a.val.baseMetric g).m z).det :=
    Complex.ext rfl (Complex.pos_iff.mp ((a.val.baseMetric g).pos z z.property).det_pos).2
  rw [atFibre_norm_sq,point_at g h _ _ a z,coefficientAt_apply,hu,coord_canonical,
    ← Complex.re_ofReal_mul,hd,he,Complex.ofReal_re]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry