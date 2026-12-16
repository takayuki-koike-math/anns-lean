module

public import Oka.SteinFactorGraph

/-! A holomorphic embedding with ambient lifts of all section germs identifies its source with the induced function space. -/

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


theorem local_glue (v : U → ℂ)
    (h : ∀ x : U, ∃ (D : Opens X) (i : D ≤ U) (_ : x.val ∈ D)
      (s : Coeff A.R D), ∀ y : D, A.ev y s = v ⟨y.val,i y.property⟩) :
    ∃ t : Coeff A.R U, ∀ y : U, A.ev y t = v y := by
  let w := fun x => if hx : x ∈ U then v ⟨x,hx⟩ else 0
  have e (x : U) : w x.val = v x := dite_eq_left x.property
  obtain ⟨s,hs⟩ := A.glue (U := U) (f := w) (by
    intro x hx
    obtain ⟨D,i,hd,s,hs⟩ := h ⟨x,hx⟩
    exact ⟨D,i,hd,s,fun y => (hs y).trans (e ⟨y.val,i y.property⟩).symm⟩)
  exact ⟨s,fun y => (hs y).trans (e y)⟩

def realize {Z : Set Y} {P : Opens Z} (B : Functions Y) (s : Coeff B.R V)
    (i : ∀ x : P, x.val.val ∈ V) : Coeff (B.induced Z).R P :=
  (⟨fun y => B.ev ⟨y.val.val,i y⟩ s,
    TopCat.PrelocalPredicate.sheafifyOf (P := Induced.pre B Z)
      ⟨V,i,s,fun _ => rfl⟩⟩ : Induced.algebra B Z P)

def rangeArrow (f : TopCat.of X ⟶ TopCat.of Y) :
    TopCat.of X ⟶ TopCat.of (Set.range f) :=
  TopCat.ofHom ⟨fun x => ⟨f x,mem_range_self x⟩,f.hom.continuous.subtype_mk _⟩

def rangeMap (g : Map A B f) : Map A (B.induced (Set.range f)) (rangeArrow f) := by
  apply Map.ofPull
  intro P t
  apply local_glue
  intro x
  obtain ⟨Q,i,hq,V,k,s,e⟩ := Induced.rep (A := B) (Y := P) t (rangeArrow f x) x.property
  let W := pre (rangeArrow f) Q
  let j : W ≤ pre f V := fun z hz => k ⟨rangeArrow f z,hz⟩
  refine ⟨W,pre_le _ i,hq,ρ A.R j (pull g.ringMap _ s),fun y => ?_⟩
  exact (A.res j y _).trans ((g.ev s ⟨y.val,j y.property⟩).trans
    (e ⟨rangeArrow f y,y.property⟩))

def Extends (A : Functions X) (B : Functions Y) (f : TopCat.of X ⟶ TopCat.of Y) :=
  ∀ (U : Opens X) (s : Coeff A.R U) (x : U),
    ∃ (D : Opens X) (i : D ≤ U) (_ : x.val ∈ D)
      (V : Opens Y) (k : D ≤ pre f V) (t : Coeff B.R V),
        ∀ y : D, A.ev ⟨y.val,i y.property⟩ s = B.ev ⟨f y,k y.property⟩ t

theorem range_chart (g : Map A B f) (m : Topology.IsEmbedding f) (d : Extends A B f) :
    Chart A (B.induced (range f)) m.toHomeomorph where
  emb := m.toHomeomorph.isOpenEmbedding
  pull := by
    intro U P i t
    let k : U ≤ pre (rangeArrow f) P := fun _ h => i h
    refine ⟨ρ A.R k (pull (rangeMap g).ringMap _ t),fun x _ => ?_⟩
    exact (A.res k x _).trans ((rangeMap g).ev t _)
  forward U s := by
    let e := m.toHomeomorph
    let P : Opens (range f) := ⟨e.symm ⁻¹' U,U.isOpen.preimage e.symm.continuous⟩
    let v (x : P) := A.ev ⟨e.symm x,x.property⟩ s
    have eq : (P : Set (range f)) = e '' (U : Set X) := by
      ext y
      exact ⟨fun h => ⟨e.symm y,h,e.apply_symm_apply y⟩,by
        rintro ⟨x,hx,rfl⟩; exact show e.symm (e x) ∈ U by rwa [e.symm_apply_apply]⟩
    suffices H : ∃ t : Coeff (B.induced (range f)).R P, ∀ y : P,
        (B.induced (range f)).ev y t = v y by
      obtain ⟨t,ht⟩ := H
      refine ⟨P,t,eq,fun x h => ?_⟩
      exact (congrArg (fun z : U => A.ev z s)
        (Subtype.ext (e.symm_apply_apply x).symm)).trans (ht ⟨e x,h⟩).symm
    apply local_glue
    intro x
    obtain ⟨D,i,hx,V,k,t,ht⟩ := d U s ⟨e.symm x,x.property⟩
    let Q : Opens (range f) := ⟨e.symm ⁻¹' D,D.isOpen.preimage e.symm.continuous⟩
    have he (y : Q) : f (e.symm y.val) = y.val.val := congrArg Subtype.val (e.apply_symm_apply y.val)
    have l (y : Q) : y.val.val ∈ V := by rw [← he y]; exact k y.property
    refine ⟨Q,fun _ h => i h,hx,realize B t l,fun y => ?_⟩
    exact (congrArg (fun z : V => B.ev z t) (Subtype.ext (he y).symm)).trans
      (ht ⟨e.symm y,y.property⟩).symm
end Oka.Grauert.SteinFactor
