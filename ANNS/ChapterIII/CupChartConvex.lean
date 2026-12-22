module

public import ANNS.ChapterIII.CupSmallCycles
public import ANNS.ChapterI.SimplexIntervalParameter
public import ANNS.ChapterI.SubdivisionVertexCone
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-! # Integral fillings in convex coordinate sets for charted simplices

The convex set need not be open. We only ask the extension of the affine
homotopy to stay in the coordinate domain near the closed simplex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup.LocalChains
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Dolbeault.ScalarForms
open ChartedSubdivision SubcomplexChains ANNS.Integral.SimplicialCochains
variable {M : TopCat.{0}} {A : Atlas M} {p : ℕ}

namespace ConvexChart

abbrev inside (A : Atlas M) (U : Set M) : (Space A).Subcomplex :=
  (SmallSingular.inSubset M U).preimage (charted A).ι

abbrev simplices (A : Atlas M) (U : Set M) : SSet.{0} := inside A U

variable {U : Set M} (a : (line A).Display) (hu : U ⊆ a.base)
  (hc : Convex ℝ (a.e '' U)) (b : M) (hb : b ∈ U)

theorem in_set (s : (simplices A U) _⦋p⦌) (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    s.val.val.down.hom x ∈ U :=
  (SmallSingular.mem_inSubset_iff M U _ s.val.val).mp s.property x

theorem in_param (s : (simplices A U) _⦋p⦌) :
    MapsTo ((diagram A).param s.val) (simplex p) U := by
  intro x hx
  change (realize s.val).choose x ∈ _
  rw [param_eq _ ⟨x,hx⟩]
  exact in_set s _

def segment (s : (simplices A U) _⦋p⦌) (t : Fin (p+1) → Fin 2) (x : ModelSpace p) : H a.dim :=
  (1-intervalParameter t x) • a.e ((diagram A).param s.val x) + intervalParameter t x • a.e b

include hc hb in
theorem segment_mem (s : (simplices A U) _⦋p⦌) (t : Fin (p+1) → Fin 2) :
    MapsTo (segment a b s t) (simplex p) (a.e '' U) := by
  intro x hx
  have ht := intervalParameter_mem t ⟨x,hx⟩
  exact hc (mem_image_of_mem a.e (in_param s hx)) (mem_image_of_mem a.e hb)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)

include hu hc hb in
theorem segment_near (s : (simplices A U) _⦋p⦌) (t : Fin (p+1) → Fin 2) :
    Near (segment a b s t) a.domain := by
  obtain ⟨W,ho,hs,hr,_⟩ := ((diagram A).smooth s.val).display a ((in_param s).mono_right hu)
  have ht := intervalParameter_smooth t
  have hd : ContDiffOn ℝ ∞ (segment a b s t) W :=
    ((contDiff_const.sub ht).contDiffOn.smul hr).add (ht.contDiffOn.smul contDiffOn_const)
  refine Near.shrink (Ω:=⊤) ⟨W,ho,hs,hd,fun _ _ => trivial⟩ ?_
  intro x hx
  obtain ⟨y,hy,e⟩ := segment_mem a hc b hb s t hx
  rw [← e]
  exact a.to_domain (hu hy)

def deform (s : (simplices A U) _⦋p⦌) (t : Δ[1] _⦋p⦌) :
    (simplices A U) _⦋p⦌ := by
  let f := segment a b s t
  have h : Near f a.domain := segment_near a hu hc b hb s t
  have hd : ContinuousOn (a.e.symm ∘ f) (simplex p) := by
    have hf : ContinuousOn f (simplex p) :=
      fun _ hx => (h.at_point hx).continuousAt.continuousWithinAt
    exact a.e.symm.continuousOn.comp hf (fun _ hx => (h.maps hx).1)
  let σ : (SmallSingular.singular M) _⦋p⦌ :=
    ULift.up (TopCat.ofHom ⟨fun x => a.e.symm (f (fromStandard p x.down).val),
      (continuousOn_iff_continuous_domRestrict.mp hd).comp
        ((continuous_fromStandard p).comp continuous_uliftDown)⟩)
  refine ⟨⟨σ,show Admissible A σ from ⟨a,f,h,fun _ => rfl⟩⟩,
    (SmallSingular.mem_inSubset_iff M U _ σ).mpr ?_⟩
  intro x
  change a.e.symm (segment a b s t (fromStandard p x.down).val) ∈ U
  obtain ⟨y,hy,e⟩ := segment_mem a hc b hb s t (fromStandard p x.down).property
  rw [← e,a.e.left_inv (a.source (hu hy))]
  exact hy

theorem deform_apply (s : (simplices A U) _⦋p⦌) (t : Δ[1] _⦋p⦌)
    (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    (deform a hu hc b hb s t).val.val.down.hom x =
      a.e.symm ((1-(x.down.map t).weights 1) • a.e (s.val.val.down.hom x)
        + (x.down.map t).weights 1 • a.e b) := by
  change a.e.symm (segment a b s t (fromStandard p x.down).val) = _
  rw [segment,intervalParameter_standard,(realize s.val).choose_spec.2.2]
  rfl

def pointMap (X : SSet.{0}) : X ⟶ VertexTuples.simplicial Unit where
  app _ := TypeCat.ofHom (fun _ _ => ())
  naturality _ _ _ := rfl

def constantAt : VertexTuples.simplicial Unit ⟶ simplices A U where
  app n := TypeCat.ofHom fun _ =>
    ⟨⟨ULift.up (TopCat.ofHom (ContinuousMap.const _ b)),
      show Admissible A _ from
        ⟨a,fun _ => a.e b,⟨univ,isOpen_univ,subset_univ _,contDiffOn_const,
          fun _ _ => a.to_domain (hu hb)⟩,
          fun _ => (a.e.left_inv (a.source (hu hb))).symm⟩⟩,
      (SmallSingular.mem_inSubset_iff M U _ _).mpr fun _ => hb⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply ULift.ext
    apply TopCat.hom_ext
    rfl

def deformation : simplices A U ⊗ Δ[1] ⟶ simplices A U where
  app _ := TypeCat.ofHom fun s => deform a hu hc b hb s.1 s.2
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (deform a hu hc b hb ((simplices A U).map f z.1)
      (Δ[1].map f z.2)).val.val.down.hom x =
      (deform a hu hc b hb z.1 z.2).val.val.down.hom (ULift.up (x.down.map f.unop.toOrderHom))
    rw [deform_apply,deform_apply]
    let g := (SSet.stdSimplex.objEquiv z.2).toOrderHom
    change a.e.symm ((1-(x.down.map (g ∘ f.unop.toOrderHom)).weights 1) •
      a.e (z.1.val.val.down.hom (ULift.up (x.down.map f.unop.toOrderHom))) +
      (x.down.map (g ∘ f.unop.toOrderHom)).weights 1 • a.e b) = _
    rw [Convexity.StdSimplex.map_comp]
    rfl

def contraction : SSet.Homotopy (𝟙 (simplices A U))
    (pointMap _ ≫ constantAt a hu b hb) where
  h := deformation a hu hc b hb
  h₀ := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (deform a hu hc b hb s (SSet.ι₀.app _ s).2).val.val.down.hom x =
      s.val.val.down.hom x
    rw [deform_apply]
    change a.e.symm ((1-(x.down.map (fun _ => (0 : Fin 2))).weights 1) •
      a.e (s.val.val.down.hom x) + (x.down.map (fun _ => (0 : Fin 2))).weights 1 • a.e b) = _
    simpa [Convexity.StdSimplex.map_const] using a.e.left_inv (a.source (hu (in_set s x)))
  h₁ := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (deform a hu hc b hb s (SSet.ι₁.app _ s).2).val.val.down.hom x = b
    rw [deform_apply]
    change a.e.symm ((1-(x.down.map (fun _ => (1 : Fin 2))).weights 1) •
      a.e (s.val.val.down.hom x) + (x.down.map (fun _ => (1 : Fin 2))).weights 1 • a.e b) = _
    simpa [Convexity.StdSimplex.map_const] using a.e.left_inv (a.source (hu hb))
  rel := by ext _ ⟨⟨_,⟨⟩⟩,_⟩

open ANNS.SimplicialChains (pushforward pushforward_generator pushforward_boundary pushforward_comp pushforward_id)

theorem augmentation_push {X Y : SSet.{0}} (f : X ⟶ Y) (z : Chain X p) :
    valueAt ℤ (pushforward f p z) (fun _ => 1) = valueAt ℤ z (fun _ => 1) := by
  have he : ((functionEquiv Y ℤ p).symm (fun _ => 1)).comp (pushforward f p) =
      (functionEquiv X ℤ p).symm (fun _ => 1) := by
    apply SimplicialChains.linearMap_ext
    intro s
    rw [LinearMap.comp_apply,pushforward_generator]
    exact (functionEquiv_symm_generator Y ℤ p (fun _ => 1) (f.app _ s)).trans
      (functionEquiv_symm_generator X ℤ p (fun _ => 1) s).symm
  exact DFunLike.congr_fun he z

theorem point_fill {X : SSet.{0}} (z : Chain X p) (h : NoBoundary z)
    (h0 : p = 0 → valueAt ℤ z (fun _ => 1) = 0) :
    ∃ w : Chain (VertexTuples.simplicial Unit) (p+1),
      ((integerComplex (VertexTuples.simplicial Unit)).d (p+1) p).hom w =
        pushforward (pointMap X) p z := by
  refine ⟨VertexTuples.cone Unit () p (pushforward (pointMap X) p z),?_⟩
  change VertexTuples.boundary Unit p _ = _
  cases p with
  | zero =>
    have he : (VertexTuples.augmentation Unit).comp (pushforward (pointMap X) 0) =
        (functionEquiv X ℤ 0).symm (fun _ => 1) := by
      apply SimplicialChains.linearMap_ext
      intro s
      rw [LinearMap.comp_apply,pushforward_generator,VertexTuples.augmentation_generator]
      exact (functionEquiv_symm_generator X ℤ 0 (fun _ => 1) s).symm
    have e : VertexTuples.augmentation Unit (pushforward (pointMap X) 0 z) = 0 :=
      (DFunLike.congr_fun he z).trans (h0 rfl)
    rw [VertexTuples.boundary_cone_zero,e,map_zero,sub_zero]
  | succ p =>
    have e : VertexTuples.boundary Unit p (pushforward (pointMap X) (p+1) z) = 0 := by
      rw [VertexTuples.boundary,← pushforward_boundary,h p rfl,map_zero]
    rw [VertexTuples.boundary_cone,e,map_zero,sub_zero]

theorem fill_contracted {X : SSet.{0}} (c : VertexTuples.simplicial Unit ⟶ X)
    (H : SSet.Homotopy (𝟙 X) (pointMap X ≫ c)) (z : Chain X p) (hz : NoBoundary z)
    (h0 : p = 0 → valueAt ℤ z (fun _ => 1) = 0) :
    ∃ w : Chain X (p+1), ((integerComplex X).d (p+1) p).hom w = z := by
  obtain ⟨t,ht⟩ := point_fill z hz h0
  let H' := H.chainComplexMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have he := congrArg (fun f : (integerComplex X).X p ⟶ (integerComplex X).X p => f.hom z)
    (H'.comm p)
  have hg := (noBoundary_iff z).mp hz
  change ((integerComplex X).d p ((ComplexShape.down ℕ).next p)).hom z = 0 at hg
  change pushforward (𝟙 X) p z =
    (H'.hom ((ComplexShape.down ℕ).next p) p).hom
      (((integerComplex X).d p ((ComplexShape.down ℕ).next p)).hom z) +
    ((integerComplex X).d ((ComplexShape.down ℕ).prev p) p).hom
      ((H'.hom p ((ComplexShape.down ℕ).prev p)).hom z) +
      pushforward (pointMap X ≫ c) p z at he
  rw [pushforward_id,hg,map_zero,zero_add,ChainComplex.prev,pushforward_comp,← ht,
    pushforward_boundary] at he
  exact ⟨(H'.hom p (p+1)).hom z + pushforward c (p+1) t, (map_add _ _ _).trans he.symm⟩

end ConvexChart

open ConvexChart

/-- Reduced integral homology vanishes in a coordinate-convex subset,
including the empty set. The filling stays inside the given set. -/
theorem convex_fill (U : Set M) (a : (line A).Display)
    (hu : U ⊆ a.base) (hc : Convex ℝ (a.e '' U)) {p : ℕ}
    (z : Chain (Space A) p)
    (hz : z ∈ chains ((SmallSingular.inSubset M U).preimage (charted A).ι) p)
    (h : NoBoundary z) (h0 : p = 0 → valueAt ℤ z (fun _ => 1) = 0) :
    ∃ w : Chain (Space A) (p+1),
      w ∈ chains ((SmallSingular.inSubset M U).preimage (charted A).ι) (p+1) ∧
      ((integerComplex (Space A)).d (p+1) p).hom w = z := by
  let S := ConvexChart.inside A U
  obtain ⟨y,rfl⟩ := (show z ∈ chains S p from hz)
  by_cases hn : U.Nonempty
  · obtain ⟨b,hb⟩ := hn
    have hy : NoBoundary y := by
      intro k e
      apply inclusion_injective S k
      rw [inclusion_boundary,map_zero]
      exact h k e
    have hy0 : p = 0 → valueAt ℤ y (fun _ => 1) = 0 := fun e =>
      (augmentation_push S.ι y).symm.trans (h0 e)
    obtain ⟨w,hw⟩ := fill_contracted _ (contraction a hu hc b hb) y hy hy0
    exact ⟨((inclusion S).f _).hom w,⟨w,rfl⟩,by rw [← inclusion_boundary,hw]⟩
  · have he : y = 0 := by
      apply (Submodule.mem_bot ℤ).mp
      apply ANNS.SimplicialCochains.chains_mem_of_generators (S : SSet) p ⊥ _ y
      intro s
      exact (hn ⟨_,in_set s (Classical.choice inferInstance)⟩).elim
    exact ⟨0,zero_mem _,by rw [he,map_zero,map_zero]⟩

end ANNS.ChapterIII.IntersectionCup.LocalChains
