module

public import Oka.CoordinateManifold
public import Oka.GrauertManifold

/-! The cohomology groups and the actual comparison maps for ordinary holomorphic maps of complex manifolds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ManifoldBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))

abbrev lift := liftReduced (manifoldMap g)

abbrev coefficients (D : Opens X) (d : ℕ) [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] := (manifold_atlas (d := d) D).scalars

abbrev charts (U : Opens Y) (n : ℕ) [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y] := manifoldFamily (Fin n → ℂ) U

abbrev FlatAt (x : D) := FlatOver (lift g) M (coefficients D d) x
abbrev FlatFibre (p : U) := FlatAlong (lift g) M p (coefficients D d)

omit [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y] in
theorem flat_fibre (p : U) :
    FlatFibre g M p ↔ ∀ x ∈ moduleSupport M, f x = p → FlatAt g M x :=
  flat_along_iff (lift g) M p (coefficients D d)

abbrev group (q : ℕ) (p : U) :=
  LocalBase.level (lift g) M q (coefficients U n) (charts U n) p

abbrev h (q : ℕ) := LocalBase.number (lift g) M q (coefficients U n) (charts U n)

abbrev higher (q : ℕ) (p : U) (j : ℕ) :=
  LocalAdic.cohomology (lift g) M q (coefficients U n) p ((charts U n).equations p) j

abbrev reduction (q : ℕ) (p : U) (j : ℕ) :=
  LocalAdic.transition (lift g) M q (coefficients U n) p ((charts U n).equations p) j 1

abbrev bad (q : ℕ) := LocalBase.exceptional (lift g) M q

variable [T2Space X] [T2Space Y]

abbrev compare (q : ℕ) (p : U) :
    LocalRank.space (unthick (manifold (Fin n → ℂ) U))
      (coefficients U n) (manifoldImage g q M) p →ₗ[ℂ] ↥(group g M q p) :=
  LocalBase.beta (lift g) M q (coefficients U n) (charts U n) (manifold_atlas D) p
end Oka.Grauert.ManifoldBase
