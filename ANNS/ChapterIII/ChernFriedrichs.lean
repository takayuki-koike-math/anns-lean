module

public import ANNS.ChapterIII.ChernTransposeProbe

/-! # ANNS III.2.107. Local weak Green comparison for the Chern complex in both directions and jointly -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace ChernPart

variable {g h} {l : ℕ} (T : ChernPart g h p q k l)

variable (W : Window a)

def chart :
    Friedrichs.Chart T.toPair (W.frame g h p q) (W.frame g h k l) axis (W.coeff g h T.side) :=
  chartOfDense T.toPair _ _ _ _ (embed_dense g h _ _) (embed_dense g h _ _)
    (W.frame_pairs g h _ _) (W.frame_pairs g h _ _)
    (fun i ↦ read g h W.small.compact W.small.within_base (T.D (W.small.test i))
      (T.d_support (isClosed_tsupport _) _ (W.small.test_supported i)))
    (fun j ↦ read g h W.small.compact W.small.within_base (T.B (W.small.test j))
      (T.b_support (isClosed_tsupport _) _ (W.small.test_supported j)))
    (fun i φ v ↦ T.forward W φ i v) (fun j φ u ↦ T.backward W φ j u)

theorem local_D : Friedrichs.Local T.toPair (scalarMap g h W.small.toMultiplier k l) :=
  (T.chart W).localize (W.frame_resolves g h k l)

theorem local_B : Friedrichs.Local T.toPair.dual (scalarMap g h W.small.toMultiplier p q) :=
  (T.chart W).dual.localize (W.frame_resolves g h p q)

theorem local_joint {i j : ℕ} (S : ChernPart g h i j p q) :
    Friedrichs.Local (T.toPair.joint S.toPair.dual rfl)
      (both (scalarMap g h W.small.toMultiplier k l) (scalarMap g h W.small.toMultiplier i j)) :=
  ((T.chart W).join (S.chart W).dual rfl).localize
    (Friedrichs.Frame.resolve_join (W.frame_resolves g h k l) (W.frame_resolves g h i j))

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
