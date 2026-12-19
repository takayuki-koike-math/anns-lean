module

public import ANNS.ChapterIII.CutoffStrongLimit

/-! # ANNS III.2.113. Joint first order graph norm of a cutoff test -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

open DisplayProbe DisplayProbe.ChernPart

variable (E : Exhaustion g P) (i : ℕ)

def cutTest (v : Tests P p q) := scalarTest (E.terms i).smooth p q v

theorem cutoff_dolbeault (v : Tests P p q) :
    ‖embed g h p (q+1) (testD P p q (cutTest g E i v))‖ ≤
      ‖embed g h p (q+1) (testD P p q v)‖ + radius i * ‖embed g h p q v‖ := by
  have hb := (antiholomorphic g h p q).gradient_D (E.terms i)
    (E.small i) (radius_pos i).le v
  let x := embed g h p (q+1) (testD P p q v)
  let y := embed g h p (q+1) (testD P p q (cutTest g E i v))
  have hz : ‖E.action h p (q+1) i x - y‖ ≤ radius i * ‖embed g h p q v‖ := hb
  have ht := norm_sub_le (E.action h p (q+1) i x) (E.action h p (q+1) i x - y)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add (E.contraction h i x) hz)

theorem cutoff_transpose (v : Tests P p (q+1)) :
    ‖embed g h p q (testB g h p q (cutTest g E i v))‖ ≤
      ‖embed g h p q (testB g h p q v)‖ + radius i * ‖embed g h p (q+1) v‖ := by
  have hb := (antiholomorphic g h p q).gradient_B (E.terms i)
    (E.small i) (radius_pos i).le v
  let x := embed g h p q (testB g h p q v)
  let y := embed g h p q (testB g h p q (cutTest g E i v))
  have hz : ‖E.action h p q i x - y‖ ≤ radius i * ‖embed g h p (q+1) v‖ := hb
  have ht := norm_sub_le (E.action h p q i x) (E.action h p q i x - y)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add (E.contraction h i x) hz)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
