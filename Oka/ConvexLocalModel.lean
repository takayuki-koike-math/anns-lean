module

public import Oka.ConvexDisc

/-! A proper local reduction with the direct-image sheaf. The open set can contain an arbitrary compact subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

structure Model (A : Functions X) (U : Opens X) where
  Y : Type
  space : TopologicalSpace Y
  sep : T2Space Y
  lc : LocallyCompactSpace Y
  countable : SecondCountableTopology Y
  B : Functions Y
  stein : IsStein B
  j : TopCat.of U ⟶ TopCat.of Y
  map : Map (onOpen A U) B j
  proper : IsProperMap j
  full : SteinFactor.FullPull (onOpen A U) B j
  conn : ∀ y, IsConnected (Fiber j y)

attribute [instance] Model.space Model.sep Model.lc Model.countable

open SteinFactor

theorem of_proper [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (a : Atlas A) (b : Atlas B) (hb : IsStein B)
    {f : TopCat.of U ⟶ TopCat.of Y} (g : Map (onOpen A U) B f) (hf : IsProperMap f) :
    Nonempty (Model A U) := by
  let _ : LocallyCompactSpace U := U.isOpen.isLocallyClosed.locallyCompactSpace
  let c := Locality.sub_atlas a U
  exact ⟨⟨Middle f,inferInstance,hausdorff c b g hf,locally_compact c b g hf,
    second_countable c b g hf,functions c b g hf,stein c b g hf hb,π f,
    connectedMap c b g hf,proper_point c b g hf,(descent c b g hf).full,connected⟩⟩

variable {D : Opens (I → ℂ)} {s : I → A.Global}

def intoDomain (h : MapsTo (A.tuple s) U D) : TopCat.of U ⟶ TopCat.of D :=
  TopCat.ofHom ⟨fun x => ⟨A.tuple s x.val,h x.property⟩,
    ((A.tuple_cont s).comp continuous_subtypeVal).subtype_mk _⟩

def intoMap [T2Space X] (a : Atlas A) (h : MapsTo (A.tuple s) U D) :
    Map (onOpen A U) (manifold (I → ℂ) D) (intoDomain h) := by
  apply Map.ofPull
  intro V t
  let F := functionOfSection D V (E := I → ℂ) t
  have e : ∀ x ∈ pre (intoDomain h) V, AnalyticAt ℂ F
      ((onOpen A U).tuple (restrict A U s) x) := by
    intro x hx
    rw [restrict_tuple]
    exact functionOfSection_analytic D V t _ ⟨intoDomain h x,hx,rfl⟩
  obtain ⟨u,hu⟩ := global_calculus (Locality.sub_atlas a U) _ _ F e
  refine ⟨u,fun x => ?_⟩
  rw [hu,restrict_tuple]
  exact functionOfSection_value D V t ⟨intoDomain h x,x.property⟩
end Oka.Grauert.Convexity
