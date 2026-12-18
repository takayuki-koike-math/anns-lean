module

public import Oka.CurveJumpLocus
public import Oka.LineSupport

/-! Open subsets of the complex plane with their intrinsic structure sheaves, and the rank-one frame. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open PowerBound


open Intrinsic
theorem locally_analytic {P : Set ℂ} (ho : IsOpen P) : ∀ p ∈ P, Second.AnalyticSetAt P p := by
  intro p hp
  refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
  filter_upwards [ho.mem_nhds hp] with y hy
  exact ⟨fun _ i => Fin.elim0 i,fun _ => hy⟩

def domain {P : Set ℂ} (ho : IsOpen P) : Coordinate (subspace P) where
  t := Subtype.val
  model := subspace_presentation (locally_analytic ho)
  openMap := ho.isOpenMap_subtypeVal

def plane : Coordinate LineSupport.A := domain isOpen_univ

def basisOne (B : Functions Y) (_ : Unit) : Sec (SheafOfModules.unit B.R) ⊤ :=
  (1 : Coeff B.R ⊤)

theorem one_frame : Frame (basisOne B) := by
  have e {V : Opens Y} (i : V ≤ ⊤) (a : Row B.R Unit V) :
      combine (basisOne B) i a =
        (show Sec (SheafOfModules.unit B.R) V from a ()) := by
    change (∑ j, a j * ρ B.R i 1) = a ()
    simp
  constructor
  · intro W i t y hy
    refine ⟨W,le_rfl,hy,(Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨fun _ => t,?_⟩⟩
    rw [rst_id]
    exact e _ _
  intro W i a ha
  funext j
  cases j
  exact (e i a).symm.trans ha

theorem unit_rank (p : Y) : size c (SheafOfModules.unit B.R) p = 1 :=
  ((rank_criterion c (one_frame (B := B)).1).mp one_frame p trivial).trans Fintype.card_unit

theorem unit_injective (p : Y) :
    Function.Injective (mult c (SheafOfModules.unit B.R) p) :=
  injective_of_free c (r := 1) ⟨⊤,trivial,Unit,inferInstance,basisOne B,Fintype.card_unit,one_frame⟩

end Oka.Grauert.Curve
