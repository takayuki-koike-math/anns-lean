module

public import Oka.CurveFree
public import Oka.CurveSemicontinuity

/-! Grauert's local criterion on a curve. Base change in degree q detects freeness of the next image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


include a h hf hM

/-- Base change in degree q is equivalent to local freeness in degree q+1. -/
theorem comparison_iff_free (p : Y) :
    BijectiveAt c u M q a p ↔ ∃ r : ℕ, FreeNear (Parameter.image u M (q+1)) p r :=
  (bijective_iff c u M q a h p).trans (injective_iff_free c (coherent c u M (q+1) a hf hM) p)

/-- Exact two-degree criterion, with the rank prescribed in degree q. -/
theorem constant_iff_free (p : Y) (r : ℕ) :
    (∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, numbers c u M q y = r) ↔
      FreeNear (Parameter.image u M q) p r ∧
      ∃ t : ℕ, FreeNear (Parameter.image u M (q+1)) p t := by
  rw [constant_iff c u M q a h hf hM,comparison_iff_free c u M q a h hf hM]

theorem constant_iff_comparisons (p : Y) :
    (∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, numbers c u M (q+1) y = numbers c u M (q+1) p) ↔
      BijectiveAt c u M q a p ∧ BijectiveAt c u M (q+1) a p := by
  rw [constant_iff c u M (q+1) a h hf hM]
  constructor
  · rintro ⟨hF,hb⟩
    exact ⟨(comparison_iff_free c u M q a h hf hM p).mpr ⟨_,hF⟩,hb⟩
  · rintro ⟨hb,hb'⟩
    rw [(numbers_eq_iff c u M (q+1) a h hf hM p).mpr hb']
    exact ⟨free_of_injective c (coherent c u M (q+1) a hf hM)
      ((bijective_iff c u M q a h p).mp hb),hb'⟩

theorem comparison_open : IsOpen {p | BijectiveAt c u M q a p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨V,hv,_,_,he⟩ := generic_comparison c u M q a h hf hM p
  apply mem_of_superset (V.isOpen.mem_nhds hv)
  intro y hy
  by_cases e : y = p
  · exact e ▸ hp
  exact (he y hy e).2

theorem comparison_discrete :
    _root_.IsDiscrete {p | ¬ BijectiveAt c u M q a p} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨V,hv,_,_,he⟩ := generic_comparison c u M q a h hf hM p
  refine ⟨V,V.isOpen,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hv,hp⟩)⟩
  exact fun y hy => Classical.byContradiction fun hn => hy.2 (he y hy.1 hn).2

end Oka.Grauert.Curve
