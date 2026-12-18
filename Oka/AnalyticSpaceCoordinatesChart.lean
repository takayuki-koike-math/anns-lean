module

public import Oka.AnalyticSpaceCoordinatesEmbedding
public import Oka.AnalyticSpaceOpenNil
public import Oka.AnalyticSpaceLocallyClosed
public import Oka.ThickeningFunctions
public import Oka.NormalizeRealize
public import Oka.NormalizeExists

/-! Lifting reduced coordinates and adding generators of the nilpotent ideal produces an immersion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm AnalyticEvaluation SteinFactor Cartan


namespace Coordinates
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable {I : Type} [Fintype I]

theorem chart {J : Type} [Fintype J] {u : X → I → ℂ}
    (h : IsStein X.A) (b : Stein.Presentation X.A u) (r : J → Coeff X.R ⊤)
    (hR : ∀ x : X, RingHom.ker (reduce X.T x) =
      Ideal.span (range (fun i => global X.R x (r i)))) :
    ∃ f : X ⟶ space (I ⊕ J), Topology.IsEmbedding f.base ∧
      ∀ x, Function.Surjective (f.stalkMap x) := by
  choose s hs using fun i : I => b.pull ⊤ (fun z => z i)
    (fun _ _ => (ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _)
  choose t ht using fun i => X.T.map_surjective h X.coherent (s i)
  let v : I ⊕ J → Coeff X.R ⊤ := Sum.elim t r
  let f := morphism v
  let π : ((I ⊕ J) → ℂ) →L[ℂ] I → ℂ :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inl i))
  have e (x : X) : π (f.base x).val = u x := by
    funext i
    exact (congrArg (X.A.ev ⟨x,trivial⟩) (ht i)).trans (hs i ⟨x,trivial⟩)
  refine ⟨f,embedding f b π e,fun x => full_onto f b π e x Sum.inr ?_⟩
  rw [show tuple f = v from tuple_morphism v]
  exact hR x

def Embeddable (X : AnalyticSpace) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (V : Opens (space I))
    (j : X ⟶ OpenPart.space V), ClosedImmersion j

theorem locally_embeddable (x : X) :
    ∃ U : Opens X, x ∈ U ∧ Embeddable (OpenPart.space U) := by
  obtain ⟨V,hv,J,fJ,a,ha⟩ := OpenPart.nil_near x
  obtain ⟨d,Z,u,v,m⟩ := Normalize.exists_model X.atlas x
  obtain ⟨S,hS,o,z⟩ := mem_nhds_iff.mp m
  obtain ⟨U,l,hU,H⟩ := X.atlas x (V ⊓ ⟨S,o⟩) ⟨hv,z⟩
  have p : Stein.Presentation (OpenPart.space U).A (fun y : U => u y) :=
    Normalize.presentation_of_param (U := U) (v := v) (Z := Z) (A := X.A)
      (fun y => hS (l y.property).2)
  have b : U ≤ V := l.trans inf_le_left
  obtain ⟨f,k,w⟩ := chart (X := OpenPart.space U) (u := fun y : U => u y) H p (fun i => OpenPart.globalSection U b (a i))
    (OpenPart.nil_sub U b ha)
  obtain ⟨O,j,c,_⟩ := closed_into_open f k w
  exact ⟨U,hU,Fin d ⊕ J,inferInstance,O,j,c⟩
end Coordinates
end Oka.Grauert.AnalyticSpace
