module

public import ANNS.ChapterIII.NadelGraphAction
public import ANNS.ChapterIII.DolbeaultFineResolutions

/-! # ANNS III.2.135. Fineness of all graph sheaves in Nadel vanishing -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
variable (ha : IncreasesTo g a s)


open Dolbeault ANNS.ChapterII.FunctionRegularity
set_option maxHeartbeats 2800000

def weights (p q : ℕ) :
    letI := b.charted
    Weights (H n) (X := TopCat.of X) (graphForms g h ha p q) := by
  letI := b.charted
  refine { glues := graph_glues g h ha p q
           act := fun U f => ((global_weight P b f).scaleCurrent U p q).restrict
             (fun _ ht => graph_smooth g h ha (global_weight P b f) ht)
           congr := ?_
           add := ?_
           mul := ?_
           const := ?_
           natural := fun _ _ _ => rfl }
  · intro U f k e S
    exact Subtype.ext ((weightK P b p q).congr U f k e
      (S : graphSpace g h ha U p q).val)
  · intro U f k S
    exact Subtype.ext ((weightK P b p q).add U f k (S : graphSpace g h ha U p q).val)
  · intro U f k S
    exact Subtype.ext ((weightK P b p q).mul U f k (S : graphSpace g h ha U p q).val)
  · intro U z S
    exact Subtype.ext ((weightK P b p q).const U z (S : graphSpace g h ha U p q).val)

def diagram (p : ℕ) :
    letI := b.charted
    LocalDeRham.Diagram (H n) (TopCat.of X) := by
  letI := b.charted
  exact ⟨graphForms g h ha p,weights g h ha p,graphDiff g h ha p,
    fun q U v => graph_square g h ha U p q v⟩

theorem fine (p q : ℕ) :
    letI := b.charted
    letI := b.real ∞
    IsFine (Coeff (TopCat.of X)) (weights g h ha p q).term := by
  let := b.charted
  let := b.real ∞
  exact (weights g h ha p q).fine

def comparison (p : ℕ) :
    letI := b.charted
    (diagram g h ha p).Morphism (diagramK P b p) := by
  letI := b.charted
  exact ⟨includeGraph g h ha p,fun _ _ _ => rfl⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
