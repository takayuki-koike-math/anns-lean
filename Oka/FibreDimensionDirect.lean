module

public import Oka.FibreDimensionVanishing
public import Oka.LeraySectionSupport
public import Oka.SupportDirect

/-! All-degree dimension bounds for supports, vanishing and uniform vanishing near a given fibre. -/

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

open AnalyticDimension

theorem jumpOn_zero (f : X ⟶ Y) (E : Set X) :
    jumpOn f E 0 = f.base '' E := by
  have e : onSet f E 0 = E := by
    refine Set.Subset.antisymm (fun _ x => x.1) (fun x i => ⟨i,?_⟩)
    obtain ⟨n,r⟩ := localDim_finite X.atlas (show x ∈ E ∩ fibreSet f x from ⟨i,rfl⟩)
    rw [r,Nat.cast_le]
    exact Nat.zero_le _
  rw [jumpOn,e]

variable {M : SheafOfModules.{0} X.R} (h : ProperSupport f.base M) (mC : Coherent X.R M)
include h mC

theorem support_bound (q : ℕ) : moduleSupport ((image f q).obj M) ⊆
    jumpOn f (moduleSupport M) q := by
  cases q with
  | zero =>
    rw [jumpOn_zero]
    exact support_direct f.lift.σ h 0
  | succ k => exact support_le_jump h mC k

theorem vanishing (b : ∀ y : Y, Bounded X.A (moduleSupport M ∩ Fiber f.base y) d)
    (hk : d < k) : IsZero ((image f k).obj M) :=
  Leray.zero_support.mpr (Set.eq_empty_of_forall_notMem fun y =>
    above_dimension h mC y (b y) Subset.rfl mC hk)

theorem simultaneous (y : Y) (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) d) :
    ∀ᶠ z in 𝓝 y, ∀ k : ℕ, d < k → z ∉ moduleSupport ((image f k).obj M) := by
  have e := not_jumpOn f (support_analytic_thickening X.T X.atlas mC)
  have t := (FibreDimension.support_analytic h mC (d+1)).closed.isOpen_compl
  filter_upwards [t.mem_nhds ((e y d).mpr b)] with z hz k r
  exact above_dimension h mC z ((e z d).mp hz) Subset.rfl mC r

omit h in
theorem proper_vanishing (g : IsProperMap f.base)
    (b : ∀ y : Y, Bounded X.A (Fiber f.base y) d)
    (hk : d < k) : IsZero ((image f k).obj M) :=
  vanishing (properSupport_of_proper g M) mC
    (fun y => (b y).subset inter_subset_right) hk
end Oka.Grauert.AnalyticSpace.FibreDimension
