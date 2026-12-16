module

public import Oka.SteinFactorUniversal

/-! Canonical comparison with any proper connected-fibre factorization having the direct-image structure sheaf. -/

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
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}


theorem full_of_iso (u : Map A C j) (hj : Function.Surjective j) [IsIso u.ringMap] :
    FullPull A C j := by
  refine ⟨hj,fun P s => ?_⟩
  let t : Coeff C.R P := (inv u.ringMap).hom.app (op P) s
  have e : pull u.ringMap P t = s := congrArg (fun l : directRing A j ⟶ directRing A j =>
    l.hom.app (op P) s) (IsIso.inv_hom_id u.ringMap)
  exact ⟨t,fun x => (congrArg (A.ev x) e.symm).trans (u.ev t x)⟩

theorem component_of_same (e : j ≫ k = f) (h : ∀ w, IsConnected (Fiber j w))
    {x y : X} (he : j x = j y) : point f x = point f y := by
  let w := j y
  have H (t : Fiber j w) : f t = k w := by
    rw [← e]
    exact congrArg k t.property
  let F (t : Fiber j w) : points univ f (k w) := ⟨t.val,trivial,H t⟩
  have hc : Continuous F := continuous_subtypeVal.subtype_mk _
  have : ConnectedSpace (Fiber j w) := isConnected_iff_connectedSpace.mp (h w)
  let a : Fiber j w := ⟨x,he⟩
  let b : Fiber j w := ⟨y,rfl⟩
  have v := isPreconnected_univ.image F hc.continuousOn
  have d := v.subset_connectedComponent (mem_image_of_mem F (mem_univ b))
    (mem_image_of_mem F (mem_univ a))
  exact (sheet_mk (F a)).symm.trans ((congrArg (sheet f (k w))
    (ConnectedComponents.coe_eq_coe'.mpr d)).trans (sheet_mk (F b)))

theorem compare_homeo [T1Space W] (hj : IsProperMap j)
    (hs : Function.Surjective j) (h : ∀ w, IsConnected (Fiber j w))
    (hk : ∀ y, (Fiber k y).Finite) (e : j ≫ k = f) :
    ∃ r : Middle f ≃ₜ W, ∀ x, r (point f x) = j x := by
  let r := comparison j (point_constant hk e)
  have t (x : X) : r (point f x) = j x := point_constant hk e _ _ (point_select _)
  have hi : Function.Injective r := by
    intro z y he
    obtain ⟨x,rfl⟩ := (quotient f).surjective z
    obtain ⟨v,rfl⟩ := (quotient f).surjective y
    exact component_of_same e h ((t x).symm.trans (he.trans (t v)))
  have ho : Function.Surjective r := by
    intro w
    obtain ⟨x,rfl⟩ := hs w
    exact ⟨point f x,t x⟩
  let l := Equiv.ofBijective r ⟨hi,ho⟩
  have hi' : Continuous l.symm := by
    apply (hj.isClosedMap.isQuotientMap hj.continuous hs).continuous_iff.mpr
    have et : l.symm ∘ j = point f := funext fun x =>
      l.injective ((l.apply_symm_apply (j x)).trans (t x).symm)
    rw [et]
    exact (quotient f).continuous
  exact ⟨⟨l,r.hom.continuous,hi'⟩,t⟩

abbrev hom (e : X ≃ₜ Y) : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨e,e.continuous⟩

theorem biholomorphic {e : X ≃ₜ Y} (u : Map A B (hom e)) (v : Map B A (hom e.symm)) :
    Chart A B e where
  emb := e.isOpenEmbedding
  pull := by
    intro U V i t
    let j : U ≤ pre (hom e) V := fun _ h => i h
    exact ⟨ρ A.R j (pull u.ringMap V t),fun x _ => (A.res j x _).trans (u.ev t _)⟩
  forward U s := by
    refine ⟨pre (hom e.symm) U,pull v.ringMap U s,?_,fun x h => ?_⟩
    · ext y
      exact ⟨fun h => ⟨e.symm y,h,e.apply_symm_apply y⟩,by
        rintro ⟨x,hx,rfl⟩; exact show e.symm (e x) ∈ U by rwa [e.symm_apply_apply]⟩
    · exact (congrArg (fun y : U => A.ev y s)
        (Subtype.ext (e.symm_apply_apply x).symm)).trans (v.ev s ⟨e x,h⟩).symm

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)
include a b g hf

theorem uniqueness [T1Space W] (u : Map A C j) [IsIso u.ringMap] (hj : IsProperMap j)
    (hs : Function.Surjective j) (h : ∀ w, IsConnected (Fiber j w))
    (hk : ∀ y, (Fiber k y).Finite) (e : j ≫ k = f) :
    ∃! r : Middle f ≃ₜ W, Chart (functions a b g hf) C r ∧
      π f ≫ hom r = j ∧ hom r ≫ k = δ f := by
  obtain ⟨r,hr⟩ := compare_homeo hj hs h hk e
  have t : π f ≫ hom r = j := by ext1 x; exact hr x
  have l : j ≫ hom r.symm = π f := by
    ext1 x
    exact (congrArg r.symm (hr x).symm).trans (r.symm_apply_apply _)
  have v : Map A C (π f ≫ hom r) := t.symm ▸ u
  have w : Map A (functions a b g hf) (j ≫ hom r.symm) := by
    rw [l]
    exact connectedMap a b g hf
  refine ⟨r,⟨biholomorphic ((descent a b g hf).descended _ v)
    ((full_of_iso u hs).descend _ w),t,unique ?_⟩,?_⟩
  · rw [← Category.assoc,t,e,factor]
  · intro r' hr'
    have m := unique (hr'.2.1.trans t.symm)
    exact Homeomorph.ext fun x =>
      congrArg (fun m : TopCat.of (Middle f) ⟶ TopCat.of W => m x) m
end Oka.Grauert.SteinFactor
