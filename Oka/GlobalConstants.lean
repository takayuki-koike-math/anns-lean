module

public import Oka.SteinIntersections
public import Oka.EmbeddedStein

/-! The canonical map from complex scalars to global functions, and its compatibility with holomorphic pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}



theorem Atlas.has_constant (a : Atlas A) (z : ℂ) :
    ∃ s : Coeff A.R ⊤, ∀ x : (⊤ : Opens X), A.ev x s = z := by
  apply A.glue (f := fun _ => z)
  intro p hp
  obtain ⟨V,_,hv,hV⟩ := a p ⊤ hp
  obtain ⟨c,hc⟩ := IsStein.calculus hV (I := Empty) Empty.elim ⊤ (fun _ => z)
    (fun _ _ => analyticAt_const)
  refine ⟨Open.up V ⊤,le_top,(Open.up_mem V ⟨p,hv⟩).mpr trivial,c,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  exact hc ⟨x,hx⟩

def Atlas.scalars (a : Atlas A) : ℂ →+* Coeff A.R ⊤ where
  toFun z := (a.has_constant z).choose
  map_one' := A.ext fun x => by rw [(a.has_constant _).choose_spec,map_one]
  map_zero' := A.ext fun x => by rw [(a.has_constant _).choose_spec,map_zero]
  map_mul' z w := A.ext fun x => by
    rw [map_mul,(a.has_constant _).choose_spec,(a.has_constant _).choose_spec,
      (a.has_constant _).choose_spec]
  map_add' z w := A.ext fun x => by
    rw [map_add,(a.has_constant _).choose_spec,(a.has_constant _).choose_spec,
      (a.has_constant _).choose_spec]

theorem Atlas.ev_scalars (a : Atlas A) (z : ℂ) (x : (⊤ : Opens X)) :
    A.ev x (a.scalars z) = z := (a.has_constant z).choose_spec x

theorem Map.scalars (g : Map A B f) (a : Atlas A) (b : Atlas B) :
    (pull g.ringMap ⊤).comp b.scalars = a.scalars := by
  ext z
  apply A.ext
  intro x
  exact (g.ev (b.scalars z) x).trans
    ((b.ev_scalars z ⟨f x,trivial⟩).trans (a.ev_scalars z ⟨x.val,trivial⟩).symm)

theorem Atlas.scalars_onto [Subsingleton Y] [Nonempty Y] (b : Atlas B) :
    Function.Surjective b.scalars := by
  intro u
  obtain ⟨p⟩ := ‹Nonempty Y›
  let t : (⊤ : Opens Y) := ⟨p,trivial⟩
  refine ⟨B.ev t u,B.ext fun x => ?_⟩
  rw [b.ev_scalars,Subsingleton.elim x t]

end Oka.Grauert
