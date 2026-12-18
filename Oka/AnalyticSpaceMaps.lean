module

public import Oka.AnalyticSpaceStalk

/-! A continuous map and a family of compatible local algebra homomorphisms determine a morphism on both structure sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}
variable (f : TopCat.of X ⟶ TopCat.of Y)
variable (φ : ∀ x : X, Y.LocalRing (f x) →+* X.LocalRing x)

structure MorphismData (f : TopCat.of X ⟶ TopCat.of Y)
    (φ : ∀ x : X, Y.LocalRing (f x) →+* X.LocalRing x) : Prop where
  sections : GermFamily.Realizable (R := X.R) (S := Y.R) (f := f) φ
  values : ∀ x r, X.residue x (φ x r) = Y.residue (f x) r
  constants : ∀ x s, φ x (Y.scalarAt (f x) s) = X.scalarAt x s

variable {f φ} (k : MorphismData f φ)

namespace MorphismData

include k in
theorem value (U : Opens Y) (s : Coeff Y.R U) (x : pre f U) :
    X.A.ev x (X.T.map (pre f U) (pull (GermFamily.morphism k.sections) U s)) =
      Y.A.ev ⟨f x.val,x.property⟩ (Y.T.map U s) := by
  have e : f x.val ∈ U := x.property
  exact (eval_germ X.T x.property _).symm.trans
    ((congrArg (X.residue x.val) (GermFamily.pull_germ k.sections e s)).trans
      ((k.values x.val _).trans (eval_germ Y.T e s)))

include k in
def underlying : Grauert.Map X.A Y.A f := by
  apply Grauert.Map.ofPull
  intro U s
  apply SteinFactor.local_glue
  intro x
  obtain ⟨V,i,hv,t,e⟩ := Y.T.onto s (f x.val) x.property
  change Y.T.map V t = ρ Y.A.R i s at e
  refine ⟨pre f V,pre_le f i,hv,_,fun z => (k.value V t z).trans ?_⟩
  rw [e,Y.A.res]

def induced : Layers.Lift X.T Y.T k.underlying where
  σ := GermFamily.morphism k.sections
  square U s := X.A.ext fun x => (k.value U s x).trans (k.underlying.ev (Y.T.map U s) x).symm

theorem induced_stalk (x : X) : pullAt k.induced x = φ x := by
  apply RingHom.ext
  intro r
  obtain ⟨U,_,h,s,rfl⟩ := StalkRing.repr r (show f x ∈ (⊤ : Opens Y) from trivial)
  exact (pullAt_germ k.induced x h s).trans (GermFamily.pull_germ k.sections h s)

def morphism : X ⟶ Y :=
  ⟨f,k.underlying,k.induced,fun x s =>
    (DFunLike.congr_fun (k.induced_stalk x) _).trans (k.constants x s)⟩

theorem stalkMap (x : X) : k.morphism.stalkMap x = φ x := k.induced_stalk x

end MorphismData

theorem morphism_data (f : X ⟶ Y) : MorphismData f.base f.stalkMap where
  sections := (GermFamily.Induces.realizable
    (σ := f.lift.σ) (fun _ s x hx => (pullAt_germ f.lift x hx s).symm))
  values := f.residue
  constants := f.scalar
end Oka.Grauert.AnalyticSpace
