module

public import Oka.FlatnessCancellation
public import Oka.ManifoldBaseData

/-! Tests for ordinary holomorphic maps between open subsets of complex manifolds of possibly different dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))

open scoped TensorProduct


variable (x : D)

abbrev parameters := pulled (lift g) x ((charts U n).equations (f x))

omit [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] in
theorem parameter_count : (parameters g x).length = n :=
  (Flatness.length (lift g) x _).trans (Coordinate.parameter_count_fin U (f x))

def Coordinates : Prop :=
  let _ := StalkRing.ring (unthick (manifold (Fin d → ℂ) D)) x
  let _ := structureAt (coefficients D d) M x
  Cancels (G (coefficients D d) M x) (parameters g x)

theorem at_iff (hM : M.IsFiniteType) : FlatAt g M x ↔ Coordinates g M x := by
  let _ := StalkRing.ring (unthick (manifold (Fin d → ℂ) D)) x
  let _ := structureAt (coefficients D d) M x
  exact (criterion (lift g) M (coefficients D d) x (manifold_atlas D) (manifold_atlas U)
    ((charts U n).equations (f x)) hM ((charts U n).regular (f x))).trans
      (cancels_iff _ _).symm

theorem fibre_iff (p : U) (hM : M.IsFiniteType) :
    FlatFibre g M p ↔ ∀ y ∈ moduleSupport M, f y = p → Coordinates g M y := by
  rw [flat_fibre]
  exact forall_congr' fun y => forall_congr' fun _ => forall_congr' fun _ => at_iff g M y hM
end Oka.Grauert.Flatness
