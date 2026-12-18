module

public import Oka.VariationDomain

/-! A positive-dimensional smooth base excludes locally constant germs at points of flat support. A torsion-free source stalk suffices in the curve case. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule Flatness AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))

variable (x : D)

abbrev TorsionFreeAtSource :=
  TorsionFree (unthick (manifold (Fin d → ℂ) D)) M (coefficients D d) x

theorem nonconstant_at (hM : M.IsFiniteType) (hn : 0 < n)
    (s : x ∈ moduleSupport M) (k : FlatAt g M x) : NonconstantAt f x :=
  nonconstant (lift g) M x (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) ((charts U n).equations (f x)) hM ((charts U n).regular _)
    ((charts U n).only _) (by rwa [show ((charts U n).equations (f x)).list.length = n
      from Coordinate.parameter_count_fin U (f x)]) s k

theorem over_curve (hM : M.IsFiniteType) (hn : n = 1)
    (t : TorsionFreeAtSource M x) (v : NonconstantAt f x) : FlatAt g M x :=
  flat_curve (lift g) M x (coefficients D d) (manifold_atlas D)
    (manifold_atlas U) ((charts U n).equations (f x)) hM ((charts U n).regular _)
    ((charts U n).only _) ((Coordinate.parameter_count_fin U (f x)).trans hn)
    (domain_at (Fin d → ℂ) D x) t v

theorem flat_iff (hM : M.IsFiniteType) (hn : n = 1) (t : TorsionFreeAtSource M x) :
    FlatAt g M x ↔ (x ∈ moduleSupport M → NonconstantAt f x) := by
  constructor
  · exact fun k s => nonconstant_at g M x hM (by omega) s k
  · intro h
    by_cases s : x ∈ moduleSupport M
    · exact over_curve g M x hM hn t (h s)
    let _ := StalkRing.ring (unthick (manifold (Fin n → ℂ) U)) (f x)
    let _ := structureAt (coefficients D d) M x
    let _ := Module.compHom (G (coefficients D d) M x) (pullAt (lift g) x)
    have := Principal.off_stalk (coefficients D d) x s
    exact inferInstanceAs (Module.Flat (stalk (manifold (Fin n → ℂ) U).R (f x))
      (G (coefficients D d) M x))
end Oka.Grauert.Variation
