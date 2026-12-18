module

public import Oka.AnalyticSpaceProjectionFibre

/-! Projection formula for finite analytic maps and arbitrary coefficient sheaves, without flatness or coherence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (N M)

open CategoryTheory.Limits

variable (e : FiniteOver f.base)
include e

theorem finite_ordinary : IsIso (ordinary f N M) :=
  (ClosedChange.iso_iff Y.scalars _).mpr (bijective f N M e)

theorem finite (q : ℕ) : IsIso (arrow f N M q) := by
  cases q with
  | zero =>
    rw [arrow_zero]
    let _ := finite_ordinary f N M e
    let _ := Tensor.map_iso (𝟙 N) (Grauert.zeroth f.lift.σ M).hom
    infer_instance
  | succ q =>
    have z : IsZero ((image f (q+1)).obj M) := Transfer.higher_zero f.lift.σ e q M
    have a : IsZero (Tensor.obj N ((image f (q+1)).obj M)) := by
      rw [IsZero.iff_id_eq_zero,← Tensor.map_id,(IsZero.iff_id_eq_zero _).mp z,Tensor.map_zero_left]
    have b : IsZero ((image f (q+1)).obj (Tensor.obj ((pull f).obj N) M)) :=
      Transfer.higher_zero f.lift.σ e q _
    exact ⟨⟨0,a.eq_of_src _ _,b.eq_of_src _ _⟩⟩

def finiteIso (q : ℕ) :
    Tensor.obj N ((image f q).obj M) ≅ (image f q).obj (Tensor.obj ((pull f).obj N) M) :=
  let _ := finite f N M e q
  asIso (arrow f N M q)
end Projection
end Oka.Grauert.AnalyticSpace
