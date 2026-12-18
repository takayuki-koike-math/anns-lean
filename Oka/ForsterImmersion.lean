module

public import Oka.ForsterGenericSeparation
public import Oka.ForsterGenericJets
public import Oka.AnalyticSpaceImmersionCoordinates

/-! Simultaneous separation and maximal ideal generation by 2d+1 functions on a possibly nonreduced Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First

theorem separating_coordinates (H : IsStein X.A) (D : ChartsLE X d) :
    ∃ s : Fin (2*d+1) → Coeff X.R ⊤,
      Function.Injective (X.A.tuple (fun k => X.T.map ⊤ (s k))) ∧
      ∀ x, CoordinatesAt s x := by
  let C := (Forster.cover H X.coherent D (unit_bound X)).some
  have t := C.generic_jets
  rw [show 1 * (d+1) + d = 2*d+1 by omega] at t
  have r := C.generic_separation H (J := Fin (2*d+1)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨a,ha,k⟩ := (dense_of_mem_residual (t.and r)).nonempty
  choose s hs using fun i => C.realize (a i)
  exact ⟨s,k s hs,fun x => coordinates_of_span s x (C.global_jets H X.coherent ha hs x)⟩

theorem injective_unramified (H : IsStein X.A) (D : ChartsLE X d) :
    ∃ f : X ⟶ Coordinates.space (Fin (2*d+1)), Function.Injective f.base ∧
      ∀ x, UnramifiedAt f x := by
  obtain ⟨s,h,u⟩ := separating_coordinates H D
  refine ⟨Coordinates.morphism s,fun _ _ e => h (congrArg Subtype.val e),
    fun x => Coordinates.unramified s id x (u x)⟩

end First
end Oka.Grauert.Forster
