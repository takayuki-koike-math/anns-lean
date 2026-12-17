module

public import ANNS.ChapterIII.DisplayWeights
public import ANNS.ChapterIII.DisplayEuclidean

/-! # ANNS III.2.20. Fiberwise positivity of the locally finite sum -/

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

namespace Weights

open scoped ComplexOrder ComplexConjugate

variable {P} (w : P.Weights)

def active (x : X) := (w.lf.point_finite x).toFinset

theorem mem_active (a : P.Display) (x : X) : a ∈ w.active x ↔ w.w a x ≠ 0 := by
  simp [active,mem_support]

def term (a : P.Display) (x : X) : V x →ₗ[ℂ] V x →ₗ⋆[ℂ] ℂ :=
  (w.w a x : ℂ) • a.euclidean x

def pair (x : X) := ∑ a ∈ w.active x, w.term a x

theorem term_eval (a : P.Display) (x : X) (u v : V x) :
    w.term a x u v = (w.w a x : ℂ) * a.euclidean x u v := rfl

theorem pair_eval (x : X) (u v : V x) :
    w.pair x u v = ∑ a ∈ w.active x, (w.w a x : ℂ) * a.euclidean x u v := by
  simp only [pair,LinearMap.sum_apply,term_eval]

theorem symmetric (x : X) (u v : V x) : w.pair x u v = conj (w.pair x v u) := by
  rw [pair_eval,pair_eval,map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [a.euclidean_symm x u v,map_mul,Complex.conj_ofReal]

theorem positive (x : X) (u : V x) (hu : u ≠ 0) : 0 < w.pair x u u := by
  obtain ⟨a,ha⟩ := w.pos x
  have hb := w.sub a (subset_closure (show x ∈ support (w.w a) from ha.ne'))
  rw [pair_eval]
  exact Finset.sum_pos' (fun b _ ↦ mul_nonneg (Complex.zero_le_real.mpr
      (w.nonneg b x)) (b.euclidean_nonneg x u))
    ⟨a,(w.mem_active a x).mpr ha.ne', mul_pos (Complex.zero_lt_real.mpr ha)
      (a.euclidean_pos hb u hu)⟩

end Weights

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
