module

public import ANNS.ChapterII.RingedMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # II.3.97. Recovering smooth maps from morphisms of structure sheaves -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open scoped ContDiff Manifold
open Filter Topology

namespace Functions

variable {X Y : TopCat.{0}} {P : Functions X} {Q : Functions Y}

abbrev base (a : P.object ⟶ Q.object) : X ⟶ Y := a.val.base

/-- Value preservation forces the whole map of sheaves for these function sheaves. -/
theorem morphism_ext {a b : P.object ⟶ Q.object} (h : base a = base b) : a = b := by
  rcases a with ⟨⟨⟨f,u⟩,hf⟩,ha⟩
  rcases b with ⟨⟨⟨g,v⟩,hg⟩,hb⟩
  change f = g at h
  subst g
  let a : P.object ⟶ Q.object := ⟨⟨⟨f,u⟩,hf⟩,ha⟩
  let b : P.object ⟶ Q.object := ⟨⟨⟨f,v⟩,hg⟩,hb⟩
  have he : u = v := by
    ext V s
    apply Subtype.ext
    funext x
    exact (sharp_value a V s x).trans (sharp_value b V s x).symm
  subst v
  rfl

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [ChartedSpace H X] [ChartedSpace H' Y]

theorem pull_smooth (a : (smooth I X).object ⟶ Q.object) (V : Opens Y)
    (g : Y → ℂ) (hg : ∀ y : V, Q.good g y) (x : X) (hx : base a x ∈ V) :
    ContMDiffAt I 𝓘(ℝ,ℂ) ∞ (g ∘ base a) x := by
  let s : Q.ring V := ⟨fun y ↦ g y.val,TopCat.PrelocalPredicate.sheafifyOf
    (P := Q.represents) (U := V) ⟨g,fun y ↦ ⟨hg y,rfl⟩⟩⟩
  let t : (smooth I X).ring (pre (base a) V) := a.val.c.app (op V) s
  obtain ⟨W,hw,i,l,hl⟩ := t.property ⟨x,hx⟩
  have hc : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ l x := (hl ⟨x,hw⟩).1
  apply hc.congr_of_eventuallyEq
  filter_upwards [W.isOpen.mem_nhds hw] with y hy
  exact ((hl ⟨y,hy⟩).2.trans (sharp_value a V s (i ⟨y,hy⟩))).symm

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ Y]

theorem smooth_of_morphism (a : (smooth I X).object ⟶ (smooth J Y).object) :
    ContMDiff I J ∞ (base a) := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨(base a).hom.continuous.continuousAt,?_⟩
  let y := base a x
  let V : Opens Y := ⟨(chartAt H' y).source,(chartAt H' y).open_source⟩
  let e := (Module.finBasis ℝ E').equivFunL
  let c := extChartAt J y
  have he : ContMDiffAt I 𝓘(ℝ,Fin (Module.finrank ℝ E') → ℝ) ∞ (e ∘ c ∘ base a) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    let g : Y → ℂ := fun z ↦ (e (c z) i : ℂ)
    have hg (z : V) : (smooth J Y).good g z := by
      have h : ContMDiffAt J 𝓘(ℝ,E') ∞ c z.val := contMDiffAt_extChartAt' z.property
      have hf := e.toContinuousLinearMap.contMDiff.contMDiffAt.comp z.val h
      exact Complex.ofRealCLM.contMDiff.contMDiffAt.comp z.val
        (contMDiffAt_pi_module_iff.mp hf i)
    have hl := pull_smooth a V g hg x (mem_chart_source H' y)
    exact Complex.reCLM.contMDiff.contMDiffAt.comp x hl
  have hc := e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x he
  apply hc.congr_of_eventuallyEq
  exact Eventually.of_forall fun z ↦ (e.symm_apply_apply (c (base a z))).symm

def example_3_97_equiv :
    {g : X → Y // ContMDiff I J ∞ g} ≃ ((smooth I X).object ⟶ (smooth J Y).object) where
  toFun g := smoothMap g.property
  invFun a := ⟨base a,smooth_of_morphism a⟩
  left_inv _ := rfl
  right_inv _ := morphism_ext rfl

end Functions
end ANNS.ChapterII.Ringed
