module

public import ANNS.ChapterIII.ConnectionDescent
public import ANNS.ChapterIII.FormEntries

/-! # ANNS III.2.19. Realizing the change of frames as a matrix of scalar zero-forms. -/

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

namespace Display

variable {P} (a b c : P.Display)

def transitionMatrix (h : a.base ≤ b.base) :
    Bidegree.WithFrame.Connection.Functions a.domain r r :=
  Matrix.of (a.entries b h)

def transitionForm (h : a.base ≤ b.base) : Square a.domain r :=
  includeM a.domain r (a.transitionMatrix b h)

theorem transition_degree (h : a.base ≤ b.base) :
    Typed 0 0 (a.transitionForm b h) := includeM_degree _

theorem transition_eq (h : a.base ≤ b.base) (v : Column b.domain r) :
    a.transform b h v =
      a.transitionForm b h *ᵥ pullC (a.substitution b h) r v :=
  act_eq (a.substitution b h) (a.entries b h) v

theorem transition_value (h : a.base ≤ b.base) (i j : Fin r) {y : H a.dim}
    (hy : y ∈ a.domain) :
    (a.transitionMatrix b h i j).val y = a.coefficient b i j (a.e.symm y) :=
  (a.entries_eq b h i j hy).eq_of_nhds

theorem transition_hol (h : a.base ≤ b.base) (i j : Fin r) :
    AnalyticOnNhd ℂ (a.transitionMatrix b h i j).val a.domain :=
  a.hol_entries b h i j

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
