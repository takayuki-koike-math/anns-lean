module

public import Oka.SteinFactorBasis
public import Oka.SteinCriterion

/-! Affine complex space and the morphism defined by a tuple of global functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


abbrev affine (I : Type) := ↥(univ : Set (I → ℂ))

abbrev O (I : Type) [Fintype I] := subspace (univ : Set (I → ℂ))

theorem euclidean (I : Type) [Fintype I] :
    Presentation (O I) (Subtype.val : affine I → (I → ℂ)) :=
  subspace_presentation fun _ _ =>
    ⟨0,Fin.elim0,fun i => Fin.elim0 i,Eventually.of_forall fun _ =>
      ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩⟩

theorem euclidean_stein (I : Type) [Fintype I] : IsStein (O I) :=
  (euclidean I).closed_stein isClosed_univ.isClosedEmbedding_subtypeVal

theorem euclidean_atlas (I : Type) [Fintype I] : Atlas (O I) :=
  let _ : LocallyCompactSpace (affine I) := isClosed_univ.locallyCompactSpace
  (embeddings (euclidean I)).atlas

def coordinates (C : Functions W) (s : I → C.Global) :
    TopCat.of W ⟶ TopCat.of (affine I) :=
  TopCat.ofHom ⟨fun x => ⟨C.tuple s x,trivial⟩,(C.tuple_cont s).subtype_mk _⟩

theorem axes (I : Type) [Fintype I] (i : I) :
    ∃ u : (O I).Global, ∀ x : affine I, (O I).val u x = x.val i := by
  obtain ⟨s,hs⟩ := (euclidean I).pull ⊤ (fun z => z i)
    (fun _ _ => (ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _)
  exact ⟨s,fun x => hs ⟨x,trivial⟩⟩

def coordinateMap (c : Atlas C) (s : I → C.Global) : Map C (O I) (coordinates C s) := by
  apply Map.ofPull
  intro P t
  apply Cartesian.by_tests c
  intro x K fK l h
  obtain ⟨u,hu,eu⟩ := (euclidean I).localRep (coordinates C s x.val) P x.property t
  choose v hv ev using fun i => h.rep (U := ⊤) trivial (s i)
  let g := fun z i => v i z
  have e : ∀ᶠ y in 𝓝 x.val, C.tuple s y = g (l y) :=
    (eventually_all.mpr ev).mono fun y hy => funext fun i => hy i trivial
  refine ⟨u ∘ g,hu.comp_of_eq (AnalyticAt.pi hv) e.self_of_nhds.symm,?_⟩
  filter_upwards [e,((coordinates C s).hom.continuous.tendsto x.val).eventually eu] with y hy he hp
  exact (he hp).trans (congrArg u hy)
end Oka.Grauert.SteinFactor
