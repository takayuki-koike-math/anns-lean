module

public import Oka.ConvexStein

/-! Remmert reduction and its universal mapping property for holomorphically convex reduced analytic spaces. -/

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

theorem atlas_of_stein [LocallyCompactSpace X] (h : IsStein A) : Atlas A := by
  apply SteinFactor.atlas_iff_embeddings.mpr
  intro x
  obtain ⟨I,fi,s,V,hx,hs⟩ := h.coordinates x
  let e := Fintype.equivFin I
  let t := s ∘ e.symm
  have ht : A.Coordinates t V := hs.more e (fun i => congrArg s (e.symm_apply_apply i))
  exact ⟨V,hx,_,_,SteinFactor.presentation ht h⟩

theorem proper_to_stein {f : TopCat.of X ⟶ TopCat.of Y} (u : Map A B f)
    (h : IsProperMap f) (k : IsStein B) : Convex A := by
  intro K hK
  exact (h.isCompact_preimage (k.convex _ (hK.image f.hom.continuous))).of_isClosed_subset
    (A.hull_closed K) (hull_maps (j := f) (A := A) (B := B)
      (fun t => ⟨SteinFactor.pullGlobal u t,SteinFactor.val_pull u t⟩))

theorem unique {r t : TopCat.of (Space A) ⟶ TopCat.of Y} (h : π A ≫ r = π A ≫ t) :
    r = t := by
  ext1 z
  obtain ⟨x,rfl⟩ := (quotient A).surjective z
  exact congrArg (fun u : TopCat.of X ⟶ TopCat.of Y => u x) h

variable [LocallyCompactSpace X] (H : Convex A) [T2Space X] [SecondCountableTopology X] (a : Atlas A)

theorem atlas : Atlas (functions H a) := by
  have := locally_compact H
  exact atlas_of_stein (stein H a)

theorem universal {f : TopCat.of X ⟶ TopCat.of Y} (u : Map A B f)
    (k : ∀ y z : Y, y ≠ z → ∃ t : B.Global, B.val t y ≠ B.val t z) :
    ∃! r : TopCat.of (Space A) ⟶ TopCat.of Y,
      Nonempty (Map (functions H a) B r) ∧ π A ≫ r = f := by
  have d (x y : X) (e : Same A x y) : f x = f y := by
    by_contra ne
    obtain ⟨s,hs⟩ := k _ _ ne
    exact hs ((SteinFactor.val_pull u s x).symm.trans
      ((e _).trans (SteinFactor.val_pull u s y)))
  let r : TopCat.of (Space A) ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨Quotient.lift (s := relation A) f d,
      (quotient A).continuous_iff.mpr f.hom.continuous⟩
  exact ⟨r,⟨⟨(descent H a).descended r u⟩,rfl⟩,fun _ h => unique (t := r) h.2⟩

include H a in
theorem reduction :
    LocallyCompactSpace (Space A) ∧ SecondCountableTopology (Space A) ∧
    ∃ (B : Functions (Space A)) (u : Map A B (π A)), Atlas B ∧ IsStein B ∧
      IsProperMap (π A) ∧ Function.Surjective (π A) ∧
      (∀ z, IsConnected (Fiber (π A) z)) ∧ IsIso u.ringMap :=
  ⟨locally_compact H,countable H,functions H a,projection H a,atlas H a,stein H a,
    proper H,(quotient A).surjective,connected H a,projection_iso H a⟩

include a in
theorem convex_iff :
    Convex A ↔ ∃ (Z : Type) (_ : TopologicalSpace Z) (C : Functions Z)
      (f : TopCat.of X ⟶ TopCat.of Z), Nonempty (Map A C f) ∧ IsProperMap f ∧ IsStein C := by
  refine ⟨fun h => ⟨Space A,inferInstance,functions h a,π A,⟨projection h a⟩,proper h,stein h a⟩,?_⟩
  rintro ⟨Z,t,C,f,⟨u⟩,hf,hC⟩
  exact proper_to_stein u hf hC
end Oka.Grauert.Convexity
