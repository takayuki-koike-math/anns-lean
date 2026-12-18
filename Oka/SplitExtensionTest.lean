module

public import Oka.SplitExtensionArrow
public import Oka.EvaluatedThick

/-! A linear map into the structure sheaf over the fixed base map gives a morphism to the split extension exactly when its products vanish. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections StalkRing Normalize AnalyticChart RegularSequence AnalyticGerm
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {B : Functions Y}
variable {T : Thickening R A} {E : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {N : SheafOfModules.{0} S}
variable (l : Layers.Lift T E g) (a : N ⟶ push l.σ (SheafOfModules.unit R))
variable {U V W : Opens Y}

def component (U : Opens Y) : Sec N U →+ Coeff R (pre f U) :=
  (ringUp l.σ U).toAddMonoidHom.comp (action a U).toAddMonoidHom

theorem component_scale (s : Coeff S U) (t : Sec N U) :
    component l a U (s • t) = pull l.σ U s * component l a U t := by
  change ringUp _ _ (action a _ (s • t)) = _
  rw [map_smul]
  rfl

theorem component_cut (i : V ≤ U) (s : Sec N U) :
    component l a V (rst N i s) = ρ R (pre_le f i) (component l a U s) := by
  change ringUp _ _ (action a _ _) = _
  rw [action_res]
  rfl

def Vanishes : Prop := ∀ (U : Opens Y) (s t : Sec N U), component l a U s * component l a U t = 0

variable (h : Vanishes l a)

def combine (h : Vanishes l a) (U : Opens Y) : Pair E N U →+* Coeff R (pre f U) where
  toFun s := pull l.σ U s.fst + component l a U s.snd
  map_zero' := by
    change pull l.σ U 0 + component l a U 0 = _
    rw [map_zero,map_zero,add_zero]
  map_one' := by
    change pull l.σ U 1 + component l a U 0 = _
    rw [map_one,map_zero,add_zero]
  map_add' s t := by
    change pull l.σ U (s.fst + t.fst) + component l a U (s.snd + t.snd) = _
    rw [map_add,map_add]
    abel
  map_mul' s t := by
    rw [Pair.fst_mul,Pair.snd_mul,map_mul,map_add,component_scale,component_scale,
      add_mul,mul_add,mul_add,h,add_zero,add_assoc]
    rw [T.comm (component l a U s.snd)]

theorem combine_incl (s : Coeff S U) :
    combine l a h U (incl E N U s) = pull l.σ U s := by
  change pull l.σ U s + component l a U 0 = _
  rw [map_zero,add_zero]

theorem combine_nil (s : Sec N U) :
    combine l a h U (nil E N U s) = component l a U s := by
  change pull l.σ U 0 + component l a U s = _
  rw [map_zero,zero_add]

def combineLift (h : Vanishes l a) (n : N.IsFiniteType) :
    Layers.Lift T (thickening E N n) g where
  σ := ObjectProperty.homMk {
    app U := RingCat.ofHom (combine l a h U.unop)
    naturality := by
      intro P Q i
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      let t : Pair E N P.unop := s
      change pull l.σ Q.unop (ρ S i.unop.le t.fst) + component l a _ (rst N i.unop.le t.snd) =
        ρ R (pre_le f i.unop.le) (pull l.σ _ t.fst + component l a _ t.snd)
      rw [map_add,component_cut,pull_res] }
  square U s := by
    let t : Pair E N U := s
    change T.map _ (pull l.σ U t.fst + component l a U t.snd) = _
    rw [map_add,l.square]
    have d : T.map (pre f U) (component l a U t.snd) = 0 := by
      apply A.ext
      intro x
      have e := congrArg ((A.ev x).comp (T.map (pre f U))) (h U t.snd t.snd)
      rw [map_mul,map_zero] at e
      exact (mul_self_eq_zero.mp e).trans (map_zero _).symm
    rw [d,add_zero]
    rfl
end Oka.Grauert.SplitExtension
