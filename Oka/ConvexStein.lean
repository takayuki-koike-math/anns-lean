module

public import Oka.ConvexCoordinates

/-! The global quotient is Stein, without a uniform bound on local dimensions. -/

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

variable [LocallyCompactSpace X] (H : Convex A) [T2Space X] [SecondCountableTopology X] (a : Atlas A)

theorem coordinates (z : Space A) :
    ∃ (I : Type) (_ : Fintype I) (s : I → (functions H a).Global) (W : Opens (Space A)),
      z ∈ W ∧ (functions H a).Coordinates s W := by
  obtain ⟨x,rfl⟩ := (quotient A).surjective z
  obtain ⟨K,hK,i,_⟩ := exists_compact_between (H {x} isCompact_singleton)
    isOpen_univ (subset_univ _)
  obtain ⟨U,hu,⟨M⟩⟩ := local_model a H (H K hK)
  have e : A.hull {x} ⊆ U := i.trans (interior_subset.trans ((A.sub_hull K).trans hu))
  have hz : point A x ∈ inner H U :=
    (mem_inner H).mpr (by rw [hull_singleton a] at e; exact e)
  let z : inner H U := ⟨point A x,hz⟩
  obtain ⟨P,hp,h⟩ := M.choose_piece (V := ⟨interior K,isOpen_interior⟩) isCompact_singleton
    ((A.sub_hull _).trans e) i
  let y : U := ⟨x,e (A.sub_hull _ rfl)⟩
  have d : M.comparison H z ∈ P.inner := by
    rw [(M.comp_eq H a z y).mpr rfl]
    exact (M.back_iff y).mp (h rfl)
  exact ⟨P.I,inferInstance,M.coordinates H a P hK hu
    (fun _ hx => interior_subset (hp hx)) z d⟩

theorem convex : Convex (functions H a) := by
  intro L hL
  have hs : Function.Surjective (π A) := (quotient A).surjective
  have h := (H _ ((proper H).isCompact_preimage hL)).image (π A).hom.continuous
  rw [SteinFactor.hull (projection H a) (descent H a).full,image_preimage_eq _ hs,
    image_preimage_eq _ hs] at h
  exact h

theorem separate (x y : Space A) (h : x ≠ y) :
    ∃ s : (functions H a).Global, (functions H a).val s x ≠ (functions H a).val s y := by
  obtain ⟨u,rfl⟩ := (quotient A).surjective x
  obtain ⟨v,rfl⟩ := (quotient A).surjective y
  by_contra! he
  exact h ((same _ _ _).mpr (fun s =>
    (value_point H a s u).symm.trans ((he _).trans (value_point H a s v))))

theorem calculus : (functions H a).Calculus := by
  intro I fi s D g hg
  let t := SteinFactor.pullGlobal (projection H a) ∘ s
  have e (x : X) : A.tuple t x = (functions H a).tuple s (π A x) :=
    funext fun i => SteinFactor.val_pull _ (s i) x
  obtain ⟨b,hb⟩ := SteinFactor.global_calculus a t (pre (π A) D) g
    (fun x hx => by rw [e]; exact hg _ hx)
  refine ⟨b,fun z => ?_⟩
  let y := (descent H a).repr z
  change A.ev y b = _
  rw [hb,e]
  exact congrArg (g ∘ (functions H a).tuple s) ((descent H a).image_repr z)

theorem stein : IsStein (functions H a) :=
  ⟨convex H a,separate H a,coordinates H a,calculus H a⟩
end Oka.Grauert.Convexity
