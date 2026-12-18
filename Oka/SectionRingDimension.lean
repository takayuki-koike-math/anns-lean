module

public import Oka.SectionRingReduced
public import Oka.AnalyticDimensionLevels

/-! A complex dimension bound suffices to identify characters on the full global algebra of a Stein space. -/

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

open AnalyticDimension

theorem single_level (H : IsStein X.A) {E : Set X} (h : AnalyticSubset X.A E)
    (b : Bounded X.A E d) (a : Obj X → ℂ) :
    ∃ s : Fin (d+1) → Obj X,
      (E ∩ {x : X | ∀ i, eval x (s i) = a (s i)}).Subsingleton := by
  induction d generalizing E with
  | zero =>
    obtain ⟨t,u⟩ := separating_discrete X.atlas H h.closed (zero_discrete X.atlas h b)
    obtain ⟨v,hv⟩ := X.T.map_surjective H X.coherent t
    refine ⟨fun _ => v,?_⟩
    intro x hx y hy
    apply u hx.1 hy.1
    have j : eval x v = eval y v := (hx.2 0).trans (hy.2 0).symm
    rwa [eval_eq,eval_eq,hv] at j
  | succ d ih =>
    obtain ⟨t,u⟩ := lower_all_levels X.atlas H h b
    obtain ⟨v,hv⟩ := X.T.map_surjective H X.coherent t
    obtain ⟨s,k⟩ := ih (AnalyticSets.inter h (level X.atlas t (a v))) (u (a v))
    let r : Fin (d+1+1) → Obj X := Fin.cons v s
    refine ⟨r,k.anti ?_⟩
    rintro x ⟨hx,j⟩
    have w : eval x v = a v := j 0
    rw [eval_eq,hv] at w
    exact ⟨⟨hx,w⟩,fun i => j i.succ⟩

theorem character_of_dimension (H : IsStein X.A) (b : Bounded X.A univ d)
    (a : Obj X →ₐ[ℂ] ℂ) : ∃! x : X, eval x = a := by
  obtain ⟨s,t⟩ := single_level H (analytic_univ X.A) b a
  rw [univ_inter] at t
  exact compact_level H a s t.isCompact

theorem eval_bijective_dimension (H : IsStein X.A) (b : Bounded X.A univ d) :
    Function.Bijective (eval (X := X)) :=
  ⟨eval_injective H,fun a => (character_of_dimension H b a).exists⟩

theorem bijective_dimension (H : IsStein Y.A) (b : Bounded Y.A univ d)
    (X : AnalyticSpace) : Function.Bijective (fun f : X ⟶ Y => map f) :=
  ⟨injective H X,fun a => ((realize_iff H a).mpr fun x =>
    (character_iff H _).mp (character_of_dimension H b ((eval x).comp a))).exists⟩
end Oka.Grauert.AnalyticSpace.SectionRing
