module

public import ANNS.ChapterIII.GrauertProper
public import ANNS.ChapterIII.GrauertNonStein
public import ANNS.ChapterIII.QConvexReduction

/-! # ANNS III.2.190. Weak 1-completeness without holomorphic convexity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1790000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Plurisubharmonic Plurisubharmonic.Chain Jet
variable {z : H 2}

open QConvexity ComplexGeometry.AnalyticGeometry

theorem manifold (θ a b : ℝ) : IsComplexManifold (space θ a b) :=
  ((torusAtlas θ).openAtlas (band a b)).manifold

theorem dimension (θ a b : ℝ) :
    ((torusAtlas θ).openAtlas (band a b)).Pure 2 := Atlas.open_pure (dim θ) _

theorem weak (θ : ℝ) (p : a < b) (j : b ≤ a+1) :
    QComplete (example_2_31_i (manifold θ a b)) .weak 1 := by
  let A := (torusAtlas θ).openAtlas (band a b)
  have h := smooth_rho θ j
  have hk : A.RealCOn 2 (rho a b) univ := by
    intro x hx
    exact (show ContDiffAt ℝ ∞ (rho a b ∘ (A.chart x).e.symm) ((A.chart x).e x)
      from h x hx).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  exact ⟨rho a b,(Atlas.space_Ck (A:=A) isOpen_univ).mpr h,compact_closure p j,
    on_weak_one.mpr ((Atlas.space_Ck_psh (A:=A) isOpen_univ).mpr ⟨hk,psh_rho θ j⟩)⟩

theorem weak_not_convex (i : Irrational θ) (p : a < b) (j : b ≤ a+1) :
    QComplete (example_2_31_i (manifold θ a b)) .weak 1 ∧
      ¬ HolomorphicallyConvex (space θ a b) ∧ ¬ SteinSpace (space θ a b) :=
  ⟨weak θ p j,not_convex i p j,not_stein i p j⟩

end ANNS.ChapterIII.GrauertTorus
