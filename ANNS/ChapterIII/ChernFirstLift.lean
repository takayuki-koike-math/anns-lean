module

public import ANNS.ChapterIII.ChernLocalData
public import ANNS.ChapterIII.RealResolution

/-! # ANNS III.2.22. The first primitive relation as an ordered Čech differential -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

namespace LogCover

variable {L} (C : L.LogCover)

variable (h : L.Metric)

def firstLift : Comparison.A (L.realSheaf 1) C.W 0 :=
  fun t ↦ L.realRes 1 (show meet C.W t ≤ C.W (t 0) from fun _ hx ↦ hx 0)
    (C.primitive h (t 0))

def secondLift : Comparison.A (L.realSheaf 0) C.W 1 := fun t ↦ C.edgeReal t

theorem first_lift :
    cm C.W (L.toClosed 1) 0 (C.firstLift h) =
      augmentation (L.cycleSheaf 2) C.W (h.chernCocycle ⊤) := by
  funext t
  apply Subtype.ext
  let e : meet C.W t ≤ C.W (t 0) := fun _ hx ↦ hx 0
  change L.realD _ 1 (L.realRes 1 e (C.primitive h (t 0))) = L.realRes 2 le_top (h.chernReal ⊤)
  rw [← L.realRes_d,C.d_primitive]
  rfl

theorem lift_difference :
    cm C.W (L.includeClosed 1) 1 (cm C.W (L.toClosed 0) 1 C.secondLift) =
      -Comparison.d (L.realSheaf 1) C.W 0 (C.firstLift h) := by
  funext t
  rw [Pi.neg_apply,coboundary_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
    ← sub_eq_add_neg,neg_sub]
  exact (C.primitive_difference h t).symm

end LogCover


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
