module

public import Oka.PointBase
public import Oka.ThickMap

/-! The map to a reduced complex point determined by global complex scalars of a thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable [Subsingleton Y]



omit [Subsingleton Y] in
theorem empty_pre (R : TopCat.Sheaf RingCat.{0} (TopCat.of X))
    (f : TopCat.of X ⟶ TopCat.of Y) {D : Opens Y} (h : ¬ Nonempty D) :
    Subsingleton (Coeff R (pre f D)) :=
  ⟨fun s t => Transfer.empty_eq (SheafOfModules.unit R) (D := pre f D)
    (fun x hx => h ⟨⟨f x,hx⟩⟩) s t⟩

variable (c : ℂ →+* Coeff R ⊤)

def pointPull (f : TopCat.of X ⟶ TopCat.of Y) (B : Functions Y) (D : Opens Y) :
    Coeff B.R D →+* Coeff R (pre f D) := by
  by_cases h : Nonempty D
  · exact (ρ R le_top).comp (c.comp (B.ev (Classical.choice h)))
  · let _ := empty_pre R f h
    exact { toFun := fun _ => 0
            map_one' := Subsingleton.elim _ _
            map_zero' := rfl
            map_add' := fun _ _ => Subsingleton.elim _ _
            map_mul' := fun _ _ => Subsingleton.elim _ _ }

theorem pointPull_top (B : Functions Y) (f : TopCat.of X ⟶ TopCat.of Y)
    (p : (⊤ : Opens Y)) (s : Coeff B.R ⊤) :
    pointPull c f B ⊤ s = c (B.ev p s) := by
  have hp : Nonempty (⊤ : Opens Y) := ⟨p⟩
  unfold pointPull
  rw [dite_eq_left hp,RingHom.comp_apply,RingHom.comp_apply,Subsingleton.elim (Classical.choice hp) p]
  exact Transfer.ρ_id _

def toPointRing (f : TopCat.of X ⟶ TopCat.of Y) (B : Functions Y) :
    B.R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R := by
  have h : ∀ (D V : Opens Y) (i : V ≤ D) (s : Coeff B.R D),
      pointPull c f B V (ρ B.R i s) = ρ R (pre_le f i) (pointPull c f B D s) := by
    intro D V i s
    by_cases hv : Nonempty V
    · obtain ⟨y,hy⟩ := hv
      have e := eq_top hy
      have e' := eq_top (i hy)
      subst V
      subst D
      rw [Transfer.ρ_id,Transfer.ρ_id]
    · exact (empty_pre R f hv).elim _ _
  refine {hom := {app := fun D => RingCat.ofHom (pointPull c f B D.unop), naturality := ?_}}
  intro D P i
  ext s
  exact h _ _ i.unop.le s

theorem toPointRing_scalars [Nonempty Y] (f : TopCat.of X ⟶ TopCat.of Y)
    (b : Atlas B) : (pull (toPointRing c f B) ⊤).comp b.scalars = c := by
  obtain ⟨p⟩ := ‹Nonempty Y›
  ext z
  exact (pointPull_top c B f ⟨p,trivial⟩ _).trans (congrArg c (b.ev_scalars _ _))

def toPointLift (T : Thickening R A) (a : Atlas A) (g : Map A B f)
    (h : (T.map ⊤).comp c = a.scalars) :
    Layers.Lift T B.trivialThickening g where
  σ := toPointRing c f B
  square := by
    intro D s
    apply A.ext
    intro x
    let p : D := ⟨f x,x.property⟩
    have e := eq_top p.property
    subst D
    change A.ev x (T.map ⊤ (pointPull c f B ⊤ s)) = A.ev x (pull g.ringMap ⊤ s)
    have he : T.map ⊤ (c (B.ev p s)) = a.scalars (B.ev p s) :=
      DFunLike.congr_fun h _
    exact (congrArg (A.ev x) ((congrArg (T.map ⊤) (pointPull_top c B f p s)).trans he)).trans
      ((a.ev_scalars _ _).trans (g.ev s x).symm)

end Oka.Grauert.Serre
