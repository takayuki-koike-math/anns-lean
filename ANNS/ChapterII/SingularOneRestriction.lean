module

public import ANNS.ChapterII.SingularOneLocal

/-! # ANNS II.3.81, II.3.85. Vanishing of periods on one open means vanishing of the ordinary singular restriction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

attribute [local instance] OrderedCech.has_ext


theorem loop_pull {Y : TopCat.{u}} (f : Y ⟶ X) (z : SingularCohomology X G 1)
    {x : Y} (p : Path x x) :
    loopValue p G (SingularEdge.ordinaryPull f G 1 z) = loopValue (p.map f.hom.continuous) G z := by
  obtain ⟨c,rfl⟩ := representative z
  change loopValue p G (SingularEdge.ordinaryPull f G 1 (SingularEdge.ordinaryClass X G 1 c)) = _
  rw [SingularEdge.ordinaryPull_class,loopValue_class]
  refine (loopValue_class p G (SingularEdge.restrict (TopCat.toSSet.map f) 1 c)).trans ?_
  apply congrArg c.val
  apply TopCat.toSSetObj₁Equiv.injective
  ext t
  change f (TopCat.toSSetObj₁Equiv (pathSimplex p) t) =
    TopCat.toSSetObj₁Equiv (pathSimplex (p.map f.hom.continuous)) t
  rw [pathSimplex,pathSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

abbrev incl (V : Opens X) : TopCat.of (V : Set X) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

theorem vanishing_iff (V : Opens X) (z : SingularCohomology X G 1) :
    Vanishing V z ↔ SingularEdge.ordinaryPull (incl V) G 1 z = 0 := by
  constructor
  · intro h
    apply of_loops_zero
    intro x p
    rw [loop_pull]
    exact h _ (by rintro _ ⟨t,rfl⟩; exact (p t).property)
  · intro h x p hp
    have hx : x ∈ V := hp ⟨0,p.source⟩
    let q : Path (⟨x,hx⟩ : V) (⟨x,hx⟩ : V) :=
      ⟨⟨fun t ↦ ⟨p t,hp ⟨t,rfl⟩⟩,p.continuous.subtype_mk _⟩,
        Subtype.ext p.source,Subtype.ext p.target⟩
    have e := loop_pull (incl V) z q
    rw [h,map_zero] at e
    exact e.symm

theorem null_vanishing (V : Opens X) (hV : (incl V).hom.Nullhomotopic)
    (z : SingularCohomology X G 1) : Vanishing V z := by
  apply (vanishing_iff V z).mpr
  let e := ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) G 1
  unfold SingularEdge.ordinaryPull
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.comp_apply]
  exact (congrArg (ANNS.Integral.SimplicialCochains.ordinaryCohomologyEquiv
    (singular (TopCat.of (V : Set X))) G 1) (SingularEdge.null_positive (m := 0) hV (e.symm z))).trans
    (map_zero _)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
