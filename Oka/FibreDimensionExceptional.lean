module

public import Oka.FibreDimensionGeneric

/-! A nonempty higher dimensional exceptional fibre imposes one extra drop in target dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem jump_mono (f : X ⟶ Y) (E : Set X) (l : q ≤ k) :
    jumpOn f E k ⊆ jumpOn f E q :=
  Set.image_mono fun _ h => ⟨h.1,(Nat.cast_le.mpr l).trans h.2⟩

theorem exceptional_bound (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (b : Bounded X.A E (n+q+1)) (v : ¬ f.base '' E ⊆ jumpOn f E q) :
    Bounded Y.A (jumpOn f E q) n := by
  have c := AnalyticSets.inter a (analytic_preimage f.hol (jumpOn_analytic f a h q))
  have i : E ∩ f.base ⁻¹' jumpOn f E q ⊂ E :=
    ⟨inter_subset_left,fun j => v (image_subset_iff.mpr fun _ hx => (j hx).2)⟩
  have d := proper_bound X.atlas a r b c i
  have t := jumpOn_bound c (proper_subset h c.closed i.1) d
  rwa [jump_inter,inter_self] at t

theorem exceptional_empty (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (b : Bounded X.A E q) (v : ¬ f.base '' E ⊆ jumpOn f E q) :
    jumpOn f E q = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨x,hx,rfl⟩
  have c := constant_of_maximal a r b hx
  apply v
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨x,hx,(c z hz).symm⟩

theorem excess_bound (a : AnalyticSubset X.A E) (r : Irreducible X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (u : Bounded X.A E (n+(k+1)+1+q)) (v : PureDim Y.A (f.base '' E) (n+(k+1)+1)) :
    Bounded Y.A (jumpOn f E (q+(k+1))) n := by
  have j := excess a h u v r.1
  have s := jump_mono f E (show q+1 ≤ q+(k+1) by omega)
  rw [show n+(k+1)+1+q = n+(q+(k+1))+1 by omega] at u
  exact exceptional_bound a r h u (fun w => j.2 (w.trans s))
end Oka.Grauert.AnalyticSpace.FibreDimension
