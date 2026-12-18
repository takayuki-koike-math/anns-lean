module

public import Oka.FibreDimensionNonisolated
public import Oka.AnalyticDimensionThrough

/-! The positive-dimensional fibre locus is analytic without any properness hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open scoped ENat

def fibreSet (f : X ⟶ Y) (x : X) := {z : X | f.base z = f.base x}

theorem analytic_set (f : X ⟶ Y) (x : X) : AnalyticSubset X.A (fibreSet f x) :=
  analytic_fibre f.hol Y.atlas (f.base x)

def dimension (f : X ⟶ Y) (x : X) : WithBot ℕ∞ :=
  AnalyticDimension.localDim X.A (fibreSet f x) x

theorem finite (f : X ⟶ Y) (x : X) : ∃ d : ℕ, dimension f x = d :=
  AnalyticDimension.localDim_finite X.atlas (E := fibreSet f x) (p := x) rfl

theorem isolated_iff (f : X ⟶ Y) (x : X) : Isolated f x ↔ dimension f x = 0 := by
  have t := AnalyticDimension.isolated_iff X.atlas (analytic_set f x) x
  have k : 0 ≤ dimension f x := by
    obtain ⟨d,r⟩ := finite f x
    rw [r]
    exact Nat.cast_nonneg _
  exact t.trans ⟨fun h => le_antisymm h k,fun h => h.le⟩

theorem positive (f : X ⟶ Y) : AnalyticSubset X.A {x | 0 < dimension f x} := by
  have e (x : X) : (¬ Isolated f x) ↔ 0 < dimension f x := by
    rw [isolated_iff]
    obtain ⟨n,t⟩ := finite f x
    rw [t]
    exact ⟨fun l => lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm l),fun u => u.ne'⟩
  simpa only [e] using nonisolated f
end Oka.Grauert.AnalyticSpace.FibreDimension
