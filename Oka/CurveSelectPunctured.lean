module

public import Oka.CurveSelectLift
public import Oka.FibreDimensionClosed

/-! The selected branch has a nontrivial punctured neighborhood; its projection avoids the exceptional point there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 138000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

theorem NormalPoint.punctured (h : NormalPoint X p) : (𝓝[≠] p).NeBot := by
  apply (frequently_iff_neBot (p := fun x => x ≠ p) (l := 𝓝 p)).mp
  intro e
  have g : ∀ᶠ x in 𝓝 p, x ∈ univ → x = p := by
    filter_upwards [e] with x r _ using not_not.mp r
  have v := (isolated_iff X.atlas (analytic_univ X.A) p).mp g
  rw [h.dim] at v
  exact one_pos.not_ge v

theorem finite_off {y : Y} (e : (Fiber f.base y).Finite) :
    ∀ᶠ x in 𝓝[≠] p, f.base x ≠ y := by
  have t : IsClosed (Fiber f.base y \ {p}) := e.sdiff.isClosed
  have b : p ∉ Fiber f.base y \ {p} := fun h => h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [t.isOpen_compl.mem_nhds b] with x v h w using v ⟨w,h⟩

theorem closed_lift (a : AnalyticSubset X.A E) (u : p ∈ E)
    (h : localDim X.A E p = 1) :
    ∃ (Z : AnalyticSpace) (j : Z ⟶ X) (z : Z), NormalPoint Z z ∧ j.base z = p ∧
      (∀ w, j.base w ∈ E) ∧ ∀ᶠ w in 𝓝[≠] z, j.base w ≠ p := by
  let P := FibreDimension.equations a
  have r : range P.inclusion.base = E :=
    (show range P.inclusion.base = P.locus from Subtype.range_val).trans
      (FibreDimension.equations_locus a)
  obtain ⟨y,rfl⟩ := r.ge u
  rw [← r,← AnalyticFiltration.closed_dimension P.immersion] at h
  obtain ⟨Z,j,z,b,k,e⟩ := lift_point h
  refine ⟨Z,j ≫ P.inclusion,z,b,congrArg P.inclusion.base k,
    fun w => r.le (mem_range_self _),?_⟩
  filter_upwards [finite_off (p := z) e] with w v q using v (P.immersion.closed.injective q)
end Oka.Grauert.AnalyticSpace.CurveSelection
