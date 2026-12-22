module

public import ANNS.ChapterIII.NadelLeibniz

/-! # ANNS III.2.135. Preservation of the weighted graph under multiplication by a smooth function -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral
variable {G F : H d.dim → ℂ}


theorem allowed_term (a : Scalar d.domain) {S : Field (Current d.domain) d.dim}
    (hd : S ∈ forms (Current d.domain) d.dim p q)
    (hf : ∀ (J : Index p d.dim) (K : Index q d.dim), readCoeff J K S ∈ allowed s d)
    (L : Index p d.dim) (M : Index (q+1) d.dim) :
    readCoeff L M (productTerm a S) ∈ allowed s d := by
  rw [← formula_93 hd]
  simp only [productTerm,map_sum,derive_simple,readCoeff_apply]
  refine Submodule.sum_mem _ fun J _ => Submodule.sum_mem _ fun K _ =>
    Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ _ (allowed_scale (hf J K) _)

theorem framed_product (a : Scalar d.domain) {S : DistributionColumn d.domain 1}
    (hd : ∀ j,S j ∈ forms (Current d.domain) d.dim p q)
    (hf : Framed s d p q S) (hu : Framed s d p (q+1) (dbarColumn S)) :
    Framed s d p (q+1) (dbarColumn fun i => currentField a (S i)) := by
  apply framed_iff.mpr
  rintro ⟨j,L,M⟩
  change readCoeff L M (onCurrents d.domain .anti (currentField a (S j))) ∈ allowed s d
  rw [field_product,map_add,scale_read]
  exact Submodule.add_mem _
    (allowed_term a (hd j) (fun J K => framed_iff.mp hf (j,J,K)) L M)
    (allowed_scale (framed_iff.mp hu (j,L,M)) a)


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

variable {a : ℕ → P.Metric}

theorem graph_smooth (ha : IncreasesTo g a s) {t : X → ℂ} (ht : P.SmoothOn ⊤ t)
    {T : P.CurrentForm U p q} (hT : T ∈ graphSpace g h ha U p q) :
    ht.scaleCurrent U p q T ∈ graphSpace g h ha U p q := by
  apply (graph_iff_framed g h ha).mpr
  intro x hx
  obtain ⟨d,i,hy,hf,hu⟩ := (graph_iff_framed g h ha).mp hT x hx
  exact ⟨d,i,hy,framed_scale hf (d.scalarOn ht),framed_product (d.scalarOn ht)
    (T.degree d i) hf hu⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
