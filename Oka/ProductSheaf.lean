module

public import Oka.ProductPredicate

/-! The sheaf of functions locally represented in product coordinates and the resulting analytic structure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable (a : Atlas A) (b : Atlas B)


variable (A B)

def res {D : Opens (X × Y)} (i : D ⟶ W) : functions A B W →+* functions A B D where
  toFun s := ⟨fun x => s.val ⟨x.val,i.le x.property⟩,
    (localPredicate A B).res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf : (Opens (X × Y))ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (functions A B U.unop)
  map i := RingCat.ofHom (res A B i.unop)
  map_id _ := by ext a p; rfl
  map_comp _ _ := by ext a p; rfl

def sheaf : TopCat.Sheaf RingCat (TopCat.of (X × Y)) :=
  ⟨presheaf A B,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of (X × Y)) (presheaf A B)).mpr
    exact (TopCat.subsheafToTypes (localPredicate A B)).property⟩

def ev (x : W) : Coeff (sheaf A B) W →+* ℂ where
  toFun s := (show functions A B W from s).val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {A B}

include a b in
theorem continuous (f : W → ℂ) (hf : Regular A B f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨I,fI,s,hs⟩ := exists_test a x.val.1
  obtain ⟨J,fJ,t,ht⟩ := exists_test b x.val.2
  obtain ⟨g,hg,he⟩ := hf x hs ht
  have h : ContinuousAt (pair s t) x.val :=
    (hs.cont.comp continuous_fst.continuousAt).prodMk_nhds
      (ht.cont.comp continuous_snd.continuousAt)
  have k : ContinuousAt (fun y : W => g (pair s t y)) x :=
    (hg.continuousAt.comp h).comp continuous_subtypeVal.continuousAt
  apply k.congr
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually he] with y hy
  exact (hy y.property).symm

def product : Functions (X × Y) where
  R := sheaf A B
  ev x := ev A B x
  res _ _ _ := rfl
  ext := by
    intro W s t h
    change (show functions A B W from s) = (show functions A B W from t)
    exact Subtype.ext (funext h)
  cont := by
    intro W s
    exact continuous a b _ (show functions A B W from s).property

theorem regular (s : Coeff (product a b).R W) :
    Regular A B (fun x : W => (product a b).ev x s) :=
  (show functions A B W from s).property

end Oka.Grauert.Cartesian
