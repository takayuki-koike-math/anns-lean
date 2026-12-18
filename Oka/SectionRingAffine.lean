module

public import Oka.SectionRingDifference
public import Oka.AnalyticSpaceCoordinatesMorphism

/-! Algebraic homomorphisms on entire functions are determined by coordinates, including in a nonreduced target ring of sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

open Coordinates IsLocalRing

theorem character_affine (a : Obj (space I) →ₐ[ℂ] ℂ) :
    a = eval (X := space I) (point fun i => a (coord i)) := by
  let p := point fun i => a (coord i)
  have k : Ideal.span (Set.range (centered p)) ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change a (coord i - (space I).scalars (a (coord i))) = 0
    rw [map_sub,show a ((space I).scalars _) = _ from a.commutes (a (coord i))]
    exact sub_self _
  ext s
  have e := k (difference p s)
  change a (s - (space I).scalars (eval (X := space I) p s)) = 0 at e
  rw [map_sub] at e
  exact (sub_eq_zero.mp e).trans (a.commutes _)

theorem stalk_ext {a b : Obj (space I) →ₐ[ℂ] Obj X}
    (e : ∀ i, a (coord i) = b (coord i)) (x : X) :
    (global X.R x).comp a.toRingHom = (global X.R x).comp b.toRingHom := by
  let p := point fun i => eval x (b (coord i))
  apply determined (R := Obj (space I)) (C := X.LocalRing x) _ _
    (maximalIdeal (X.LocalRing x)) (Ideal.IsMaximal.ne_top inferInstance) (centered p)
  · intro s
    refine ⟨(space I).scalars (eval (X := space I) p s),?_,difference p s⟩
    exact congrArg (global X.R x) ((map_scalar a _).trans (map_scalar b _).symm)
  · intro i
    apply congrArg (global X.R x)
    change a (centered p i) = b (centered p i)
    rw [centered,map_sub,map_sub,map_scalar,map_scalar,e]
  · intro i
    apply (maximal_iff (X := X) x _).mpr
    change eval x (b (centered p i)) = 0
    rw [centered,map_sub,map_scalar,map_sub,eval_scalar]
    exact sub_self _

theorem affine_ext {a b : Obj (space I) →ₐ[ℂ] Obj X}
    (e : ∀ i, a (coord i) = b (coord i)) : a = b := by
  ext s
  apply GermFamily.germ_ext
  intro x
  exact DFunLike.congr_fun (stalk_ext e x.val) s

theorem affine_bijective (X : AnalyticSpace) (I : Type) [Fintype I] :
    Function.Bijective (fun f : X ⟶ space I => map f) := by
  constructor
  · intro f g e
    apply (equivalence X I).injective
    funext i
    exact DFunLike.congr_fun e (coord i)
  · intro a
    let s : I → Obj X := fun i => a (coord i)
    refine ⟨morphism (X := X) s,affine_ext ?_⟩
    intro i
    exact congrFun (tuple_morphism (X := X) s) i
end Oka.Grauert.AnalyticSpace.SectionRing
