module

public import ANNS.ChapterIII.L2CurrentExtension
public import ANNS.ChapterIII.BoundaryNakanoDomain

/-! # ANNS III.2.119. The maximal Hilbert graph gives the bundle-current equation on a complete metric -/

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

open LocalDolbeault WithLp DisplayProbe.ChernPart

theorem distribution_continuous (a : P.Inside ⊤) (p q : ℕ) (i : Fin r)
    (η : Field (Test a.val.domain) a.val.dim) :
    Continuous fun u : L2Forms g h p q ↦ action a.val.domain
      ((asDistribution g h p q u).val a i) η :=
  l2Column_continuous g h a p q i η

theorem distribution_d_continuous (a : P.Inside ⊤) (p q : ℕ) (i : Fin r)
    (η : Field (Test a.val.domain) a.val.dim) :
    Continuous fun u : L2Forms g h p q ↦ action a.val.domain
      ((P.currentDbar ⊤ p q (asDistribution g h p q u)).val a i) η := by
  change Continuous fun u : L2Forms g h p q ↦ action a.val.domain
    (onCurrents a.val.domain .anti (l2Column g h a u i)) η
  simp only [action_derivative .anti (l2Column_type g h a _ _) η]
  exact continuous_const.mul (l2Column_continuous g h a p q i _)

theorem distribution_minimal (u : L2Forms g h p q) (v : L2Forms g h p (q+1))
    (he : toLp 2 (u,v) ∈ (dolbeaultPair g h p q).minimal) :
    P.currentDbar ⊤ p q (asDistribution g h p q u) = asDistribution g h p (q+1) v := by
  apply CurrentForm.ext
  intro a ha i
  apply action_ext
  intro φ w
  let η := φ ⊗ₜ[ℂ] w
  let P' := dolbeaultPair g h p q
  have hc := (prodContinuousLinearEquiv 2 ℂ (L2Forms g h p q) (L2Forms g h p (q+1))).continuous
  have h₁ := (distribution_d_continuous g h ⟨a,ha⟩ p q i η).comp hc.fst
  have h₂ := (distribution_continuous g h ⟨a,ha⟩ p (q+1) i η).comp hc.snd
  apply closure_minimal (s := (P'.testGraph.range : Set _)) _ (isClosed_eq h₁ h₂) he
  rintro _ ⟨t,rfl⟩
  change action a.domain ((P.currentDbar ⊤ p q
      (asDistribution g h p q (embed g h p q t))).val ⟨a,ha⟩ i) η =
    action a.domain ((asDistribution g h p (q+1)
      (embed g h p (q+1) (testD P p q t))).val ⟨a,ha⟩ i) η
  rw [asDistribution_test,asDistribution_test,embedForm_dbar,testAsForm_d]

theorem distribution_graph (hc : g.Complete)
    {u : L2Forms g h p q} {v : L2Forms g h p (q+1)}
    (he : (u,v) ∈ (dolbeault g h p q).graph) :
    P.currentDbar ⊤ p q (asDistribution g h p q u) = asDistribution g h p (q+1) v :=
  distribution_minimal g h u v ((chern_graph (antiholomorphic g h p q) hc u v).mp he)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
