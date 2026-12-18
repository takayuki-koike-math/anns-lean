module

public import ANNS.ChapterIII.CrossingParameters
public import ANNS.ChapterIII.PullFamily
public import ANNS.ChapterIII.SmoothSubspace

/-! # ANNS III.2.69. Normal crossings, simple normal crossings and reduced support, allowing the empty set. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open AnalyticGeometry.Codimension

/-- Coordinates of a model patch, translated to its centre. The choice of a finite
set of indices allows the chart to be permuted without changing the condition. -/
def InChart (A : Set R.space) (i : model D ⟶ R) (p : D) (s : Finset (Fin n)) : Prop :=
  ∀ᶠ q in 𝓝 p, i.val.base q ∈ A ↔ ∃ j ∈ s, q.val j = p.val j

def NormalAt (R : LocRingSpC) (A : Set R.space) (x : R.space) : Prop :=
  ∃ (a : Patch R x) (s : Finset (Fin a.dim)), s.Nonempty ∧ InChart A a.i a.center s

def Normal (R : LocRingSpC) (A : Set R.space) : Prop :=
  Hypersurface R A ∧ ∀ x ∈ A, NormalAt R A x

def Simple (R : LocRingSpC) (A : Set R.space) : Prop :=
  Normal R A ∧ ∀ B ∈ Components.components R A, ∀ x ∈ B, ∃ n, SmoothLocus.At R B x n

def HasSNC (L : Weil.Divisor R) : Prop :=
  Weil.Effective L ∧ Simple R (Weil.support L)

theorem definition_2_69 (R : LocRingSpC) (A : Set R.space) :
    Simple R A ↔
    (Hypersurface R A ∧ ∀ x ∈ A, ∃ (a : Patch R x) (s : Finset (Fin a.dim)), s.Nonempty ∧
      ∀ᶠ q in 𝓝 a.center, a.i.val.base q ∈ A ↔ ∃ j ∈ s, q.val j = a.center.val j) ∧
    ∀ B ∈ Components.components R A, ∀ x ∈ B, ∃ n, SmoothLocus.At R B x n :=
  Iff.rfl

theorem simple_empty (h : IsComplexManifold R) : Simple R ∅ := by
  refine ⟨⟨⟨h,?_,fun _ hx ↦ False.elim hx⟩,fun _ hx ↦ False.elim hx⟩,?_⟩
  · rw [← (Weil.support_empty (0 : Weil.Divisor R)).mpr rfl]
    exact Weil.analytic_support (example_2_31_i h) _
  exact fun _ hb _ hx ↦ False.elim (hb.1.2.2 hx)

theorem zero (h : IsComplexManifold R) : HasSNC (0 : Weil.Divisor R) := by
  refine ⟨fun _ ↦ le_rfl,?_⟩
  rw [(Weil.support_empty _).mpr rfl]
  exact simple_empty h

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
