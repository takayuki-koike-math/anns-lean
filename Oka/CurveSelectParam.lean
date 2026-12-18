module

public import Oka.CurveSelectDisc

/-! The inverse coordinate after rescaling is an injective morphism of complex spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)
variable {L : Type} [TopologicalSpace L] {B : Functions L} (c : Curve.Coordinate B)

theorem coordinate_hol (x : L) (f : L → ℂ) :
    Normalize.Hol B x f ↔ ∃ g, AnalyticAt ℂ g (c.t x) ∧ f =ᶠ[𝓝 x] g ∘ c.t := by
  have : Nonempty L := ⟨x⟩
  exact (Normalize.param_of_presentation c.model
    (Function.leftInverse_invFun c.model.embedding.injective) x).represent f

include c in
theorem parameter (x : L) :
    ∃ j : TopCat.of ball ⟶ TopCat.of L, Nonempty (Map (subspace ball) B j) ∧
      Function.Injective j ∧ j center = x := by
  have : Nonempty L := ⟨x⟩
  obtain ⟨φ,h,i,e,r⟩ := shrink c x
  let u : ball → L := fun z => Function.invFun c.t (φ z)
  have t (z : ball) : c.t (u z) = φ z := Function.invFun_eq (r z.property)
  have d := c.model.embedding.injective
  have b : Continuous u := by
    apply c.model.embedding.isInducing.continuous_iff.mpr
    rw [show c.t ∘ u = φ ∘ Subtype.val from funext t]
    exact (continuous_iff_continuousAt.mpr fun z => (h z).continuousAt).comp continuous_subtypeVal
  refine ⟨TopCat.ofHom ⟨u,b⟩,⟨Normalize.ofHol ?_⟩,?_,d ((t center).trans e)⟩
  · intro z f a
    change Normalize.Hol _ (u z) f at a
    obtain ⟨g,w,k⟩ := (coordinate_hol c _ f).mp a
    rw [t] at w
    refine (coordinate_hol unitChart z _).mpr ⟨g ∘ φ,w.comp (h z.val),?_⟩
    filter_upwards [(b.tendsto z).eventually k] with y l
    exact l.trans (congrArg g (t y))
  · intro y z l
    exact Subtype.ext (i ((t y).symm.trans ((congrArg c.t l).trans (t z))))

theorem chart_parameter (Z : AnalyticSpace) (c : Curve.Coordinate Z.A) (x : Z) :
    ∃ j : disc ⟶ Z, Function.Injective j.base ∧ j.base center = x := by
  obtain ⟨j,⟨h⟩,i,e⟩ := parameter c x
  let _ : LocallyCompactSpace ball :=
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨fromReduced unitChart.atlas h,i,e⟩
end Oka.Grauert.AnalyticSpace.CurveSelection
