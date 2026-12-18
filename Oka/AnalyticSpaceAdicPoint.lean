module

public import Oka.AnalyticSpaceAdicKernel
public import Oka.AnalyticSpacePointIdeal
public import Oka.AnalyticSpaceBaseDetectEpi

/-! The closed n-th infinitesimal neighbourhood of a point, with canonical centre and the exact kernel on arbitrary module stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {Y : AnalyticSpace} (y : Y)

def thickPoint (n : ℕ) : ClosedIdeal Y :=
  ⟨power Y.T (pointIdeal y).ideal (n+1),(pointIdeal y).finite.pow Y.T (n+1)⟩

theorem thick_locus (n : ℕ) : (thickPoint y n).locus = {y} :=
  (zeros_power Y.T (pointIdeal y).ideal (Nat.succ_pos n)).trans (pointIdeal_locus y)

theorem thick_subsingleton (n : ℕ) : Subsingleton (thickPoint y n).space := by
  constructor
  intro s t
  have e : ∀ a : (thickPoint y n).locus, a.val = y :=
    fun a => (thick_locus y n).le a.property
  exact Subtype.ext ((e s).trans (e t).symm)

def centre (n : ℕ) : (thickPoint y n).space :=
  (⟨y, (thick_locus y n).ge (Set.mem_singleton y)⟩ : (thickPoint y n).locus)

theorem centre_eq (n : ℕ) : (thickPoint y n).inclusion.base (centre y n) = y := rfl

variable (n : ℕ) (P : SheafOfModules.{0} Y.R)

abbrev truncate : G Y.scalars P y →ₗ[ℂ]
    G (thickPoint y n).space.scalars ((pull (thickPoint y n).inclusion).obj P) (centre y n) :=
  unitLinear (thickPoint y n).inclusion (centre y n) P

theorem truncate_onto : Function.Surjective (truncate y n P) :=
  unit_onto _ _ P ((thickPoint y n).immersion.onto (centre y n))

theorem truncate_kernel (x : G Y.scalars P y) :
    truncate y n P x = 0 ↔ FormalLifts.InPower Y.scalars y (maximal Y.T y) P (n+1) x := by
  let _ := structureAt Y.scalars P y
  have a := unit_kernel (thickPoint y n).inclusion (centre y n) P
    ((thickPoint y n).immersion.onto _) x
  dsimp only at a
  rw [ClosedIdeal.kernel] at a
  refine a.trans ?_
  change x ∈ (pointIdeal y).ideal y ^ (n+1) •
      (⊤ : Submodule (Y.LocalRing y) (G Y.scalars P y)) ↔ _
  rw [pointIdeal_here]
  rfl
end BaseChange
end Oka.Grauert.AnalyticSpace
