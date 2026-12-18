module

public import Oka.ComponentsJoint
public import Oka.SteinSubspaceSheaf

/-! The reduced restriction of a possibly nonreduced structure sheaf to an arbitrary subset. Scalars are locally restrictions of ambient holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

def inclusion (E : Set Y) : TopCat.of E ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

abbrev cut (E : Set Y) (U : Opens Y) : Opens E := (Opens.map (inclusion E)).obj U

theorem cut_le (E : Set Y) (i : V ≤ U) : cut E V ≤ cut E U :=
  fun _ h => i h

def scalar (E : Set Y) (U : Opens Y) :
    Coeff S U →+* Coeff (B.induced E).R (cut E U) where
  toFun s := ⟨fun x : cut E U => B.ev (⟨x.val.val,x.property⟩ : U) (D.map U s),
    TopCat.PrelocalPredicate.sheafifyOf (P := Induced.pre B E)
      ⟨U,fun x => x.property,D.map U s,fun _ => rfl⟩⟩
  map_one' := (B.induced E).ext fun x => by
    change B.ev (⟨x.val.val,x.property⟩ : U) (D.map U 1) = 1
    rw [map_one,map_one]
  map_zero' := (B.induced E).ext fun x => by
    change B.ev (⟨x.val.val,x.property⟩ : U) (D.map U 0) = 0
    rw [map_zero,map_zero]
  map_add' s t := (B.induced E).ext fun x => by
    change B.ev (⟨x.val.val,x.property⟩ : U) (D.map U (s + t)) = _
    rw [map_add,map_add]
    rfl
  map_mul' s t := (B.induced E).ext fun x => by
    change B.ev (⟨x.val.val,x.property⟩ : U) (D.map U (s * t)) = _
    rw [map_mul,map_mul]
    rfl

theorem scalar_eval (s : Coeff S U) (x : cut E U) :
    (B.induced E).ev x (scalar D E U s) =
      B.ev (⟨x.val.val,x.property⟩ : U) (D.map U s) := rfl

theorem scalar_res (E : Set Y) (i : V ≤ U) (s : Coeff S U) :
    scalar D E V (ρ S i s) = ρ (B.induced E).R (cut_le E i) (scalar D E U s) := by
  apply (B.induced E).ext
  intro y
  rw [(B.induced E).res,scalar_eval,scalar_eval,D.map_res,B.res]

def map (E : Set Y) :
    S ⟶ ((Opens.map (inclusion E)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology E)).obj (B.induced E).R where
  hom := {
    app U := RingCat.ofHom (scalar D E U.unop)
    naturality := by
      intro U V i
      apply RingCat.hom_ext
      ext s
      exact scalar_res D E i.unop.le s
  }
end Oka.Grauert.Restriction
