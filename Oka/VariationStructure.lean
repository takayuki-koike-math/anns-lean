module

public import Oka.VariationCollapsed
public import Oka.SharpStalk

/-! For the structure sheaf over a smooth curve flatness at a point is equivalent to nonconstancy on its component. -/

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

theorem unit_free :
    LocalRank.FreeAt (coefficients D d)
      (SheafOfModules.unit (structureSheaf (E := Fin d → ℂ) D)) x := by
  let _ := structureAt (coefficients D d)
    (SheafOfModules.unit (structureSheaf (E := Fin d → ℂ) D)) x
  exact Module.Free.of_equiv (_root_.Oka.Grauert.Nullstellensatz.unitEquiv (coefficients D d) x)

theorem unit_support :
    x ∈ moduleSupport (SheafOfModules.unit (structureSheaf (E := Fin d → ℂ) D)) := by
  by_contra h
  have e := _root_.Oka.Grauert.Nullstellensatz.unitEquiv (coefficients D d) x
  have t := Principal.off_stalk (coefficients D d) x h
  have := StalkRing.nontrivial (unthick (manifold (Fin d → ℂ) D)) x
  exact zero_ne_one (e.injective (t.elim (e 0) (e 1)))

variable [T2Space X] [SecondCountableTopology D]

theorem unit_flat_iff (hn : n = 1) :
    FlatAt g (SheafOfModules.unit _) x ↔ NonconstantAt f x := by
  have t := torsion_free _ x (coefficients D d) (unthick (manifold (Fin d → ℂ) D))
    (unit_free x)
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  refine (flat_iff g _ x (manifold_atlas D).coherent.1 hn t).trans ?_
  exact ⟨fun k => k (unit_support x),fun h _ => h⟩

variable [T2Space Y]

theorem unit_flat [PreconnectedSpace D] (hn : n = 1) (v : ∃ y z, f y ≠ f z) :
    FlatAt g (SheafOfModules.unit _) x :=
  (unit_flat_iff g x hn).mpr (everywhere g v x)

theorem bundle_flat [PreconnectedSpace D] (hM : M.IsFiniteType) (hn : n = 1)
    (v : ∃ y z, f y ≠ f z) (t : LocalRank.FreeAt (coefficients D d) M x) :
    FlatAt g M x :=
  Variation.over_curve g M x hM hn
    (torsion_free M x _ (unthick (manifold (Fin d → ℂ) D)) t) (everywhere g v x)
end Oka.Grauert.Variation
