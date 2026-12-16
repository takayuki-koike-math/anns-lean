module

public import Oka.CutBoundedCover
public import Oka.SmoothGrauert

/-! Grauert's direct image theorem, including singularities and locally nilpotent thickenings. No bound is imposed on fibre dimension or on the degree of the derived functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Cartan
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)





/-- The estimates on an ordinary Čech complex are derived locally on the
source. Neither the preimage of the whole polydisc nor its fibres need be Stein. -/
theorem polydisc_graph : Poly.GraphInput := by
  intro T _ _ _ _ E I _ r u v a hu L hL
  let _ := (polydisc (0 : I → ℂ) r).isOpen.locallyCompactSpace
  exact Cut.graph_input v a hu hL (Cut.polydiscBase _)

/-- The proper mapping theorem in the general form stated in GeneralGrauert. -/
theorem general : GeneralCase := general_of_graph polydisc_graph

theorem reduced : ReducedCase := general_iff_reduced.mp general

include a b hf hM in
/-- Every higher direct image of a coherent module under a proper holomorphic
map of reduced analytic spaces is coherent. This includes degree zero. -/
theorem proper_coherent (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) :=
  reduced g a b hf hM q

variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B}

/-- Grauert's direct image theorem in the presence of nilpotents.
The morphism on the two ringed spaces is compatible with the given reductions. -/
theorem grauert {v : Map A B f} (u : Layers.Lift T D v) (a : Atlas A) (b : Atlas B)
    (hf : IsProperMap f) {N : SheafOfModules.{0} R} (hN : Coherent R N) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj N) :=
  general u a b hf hN q

end Oka.Grauert
