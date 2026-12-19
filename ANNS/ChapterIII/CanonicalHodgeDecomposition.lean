module

public import ANNS.ChapterIII.DeRhamRepresentatives

/-! # ANNS III.2.126. The canonical type maps and metric independence of their direct sum -/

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

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

variable [T2Space X] [CompactSpace X]
open Dolbeault

theorem pure_independent (hg : g.Kahler) {b' : A.Pure m} (g' : Fundamental.Metric b')
    (hg' : g'.Kahler) (e : p+q=k) :
    pureMap g u hg e = pureMap g' u hg' e := by
  apply LinearMap.ext
  intro c
  have h := pureMap_value g u hg e (representative g' u p q c)
    (representative_closed g' u hg' c)
  rw [represent] at h
  exact h

theorem decomposition_apply (hg : g.Kahler) (v : DolPieces P k) :
    decomposition g u hg k v =
      ∑ i : Fin (k+1), pureMap g u hg (p := i.val) (q := k-i.val)
        (Nat.add_sub_of_le (by omega)) (v i) := by
  let c (i : Fin (k+1)) : cycles u k :=
    pureCycle u (representative_closed g u hg (v i)) (Nat.add_sub_of_le (by omega))
  change _ = ∑ i, toClass u k (c i)
  rw [← map_sum]
  let a : HarmonicPieces g u.metric k := fun i ↦
    (harmonicIso g u.metric i.val (k-i.val)).symm (v i)
  change toClass u k (Submodule.inclusion (harmonic_closed g u)
    (harmonicSum g u hg k a)) = _
  apply congrArg
  apply Subtype.ext
  have f := map_sum (cycles u k).subtype c Finset.univ
  exact (assemble_sum (forgetHarmonic g u.metric k a)).trans f.symm

theorem metric_independent (hg : g.Kahler) {b' : A.Pure m} (g' : Fundamental.Metric b')
    (hg' : g'.Kahler) (k : ℕ) :
    decomposition g u hg k = decomposition g' u hg' k := by
  apply LinearEquiv.ext
  intro v
  rw [decomposition_apply,decomposition_apply]
  exact Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun
    (pure_independent g u hg g' hg' (p := i.val) (q := k-i.val)
      (Nat.add_sub_of_le (by omega : i.val ≤ k))) (v i)

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
