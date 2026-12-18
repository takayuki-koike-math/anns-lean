module

public import Oka.PrincipalPartsBase
public import Oka.FibreDimensionCartesianLocus
public import Oka.FibreDimensionCompactImage
public import Oka.FibreDimensionDirect

/-! Incidence on the base for an arbitrary increasing condition on the entire Hilbert--Samuel function along the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
variable {M : SheafOfModules.{0} X.R} {w : W} {n k : ℕ}

def atSource (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (P : (ℕ → ℕ) → Prop) : Set X :=
  moduleSupport M ∩ {x | P (relativeLength f M x)}

def atTarget (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (P : (ℕ → ℕ) → Prop) (n : ℕ) : Set Y :=
  jumpOn f (atSource f M P) n

variable {P : (ℕ → ℕ) → Prop}

theorem at_source (f : X ⟶ Y) (m : Coherent X.R M) (p : Monotone P) :
    AnalyticSubset X.A (atSource f M P) :=
  AnalyticSets.inter (support_analytic_thickening X.T X.atlas m)
    ((relative_profile f m).increasing P p)

theorem at_target (h : ProperSupport f.base M) (m : Coherent X.R M) (p : Monotone P) (n : ℕ) :
    AnalyticSubset Y.A (atTarget f M P n) :=
  jumpOn_analytic f (at_source f m p)
    (proper_subset h (at_source f m p).closed inter_subset_left) n

theorem target_zero (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (P : (ℕ → ℕ) → Prop) (y : Y) :
    y ∈ atTarget f M P 0 ↔ ∃ x ∈ moduleSupport M, f.base x = y ∧ P (relativeLength f M x) := by
  rw [atTarget,jumpOn_zero]
  exact ⟨fun ⟨x,⟨a,b⟩,c⟩ => ⟨x,a,c,b⟩,fun ⟨x,a,b,c⟩ => ⟨x,⟨a,c⟩,b⟩⟩

theorem source_pull (u : IsPullback j g f i) (m : Coherent X.R M) (P : (ℕ → ℕ) → Prop) :
    atSource g ((pull j).obj M) P = j.base ⁻¹' atSource f M P := by
  rw [atSource,atSource,support_pull j m.1,relative_pull u m P,Set.preimage_inter]

theorem target_pull (u : IsPullback j g f i) (m : Coherent X.R M) (p : Monotone P) (n : ℕ) :
    atTarget g ((pull j).obj M) P n = i.base ⁻¹' atTarget f M P n := by
  rw [atTarget,source_pull u m,atTarget,jumpOn_pull u (at_source f m p)]
end Oka.Grauert.AnalyticSpace.PrincipalParts
