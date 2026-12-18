module

public import Oka.AnalyticPullbackJets
public import Oka.SquareSupportJets

/-! The actual pullback of a sheaf to the constructed product, including support, coherence and flatness over fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan BaseSquare TraceChange
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable {M : SheafOfModules.{0} A.R}

abbrev moduleOn (M : SheafOfModules.{0} A.R) :=
  (Ringed.back (topMap u v a c b).σ).obj M

abbrev change (q : ℕ) (M : SheafOfModules.{0} A.R) :=
  pullChange (square u v a c b) a.scalars (constants u v a c) q M

theorem proper_module [T2Space Z] [LocallyCompactSpace Z] (hf : ProperSupport f M) :
    ProperSupport (second u v a c) (moduleOn u v a c b M) :=
  cartesian_back (square u v a c b) a.scalars (constants u v a c)
    (unthick A) (thick u v a c b) (cartesian u v a c b) hf

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]

theorem coherent_module (hm : Coherent A.R M) :
    Coherent (sheaf u v a c) (moduleOn u v a c b M) :=
  Ringed.back_coherent (topMap u v a c b).σ a.scalars (constants u v a c)
    (thick u v a c b) (unthick A) hm (coherent u v a c b)

theorem coherent_image (hf : ProperSupport f M) (hm : Coherent A.R M) (q : ℕ) :
    Coherent C.R (((direct (vertical u v a c b).σ).rightDerived q).obj (moduleOn u v a c b M)) :=
  grauert u v a c b _ (coherent_module u v a c b hm) (proper_module u v a c b hf) q

theorem flat_module (hm : Coherent A.R M) (z : Z)
    (l : FlatAlong (liftReduced u) M (r z) a.scalars) :
    FlatAlong (vertical u v a c b) (moduleOn u v a c b M) z (constants u v a c) := by
  let _ := locally_compact u v a c b
  let η := (topMap u v a c b).σ
  let T' := thick u v a c b
  exact flat_of_tests (liftReduced u) (vertical u v a c b) (liftReduced v)
    (square u v a c b) (Ringed.unit η M) a.scalars (constants u v a c) z
    (atlas u v a c b) c (Ringed.back_finite η a.scalars (constants u v a c) T'
      (unthick A) hm.1) l (jets u v a c b z).jets
    (fun w => Ringed.unit_tensor η a.scalars (constants u v a c) w.val M T' (unthick A))
end Oka.Grauert.AnalyticPullback
