module

public import ANNS.ChapterIII.StrongExhaustion
public import ANNS.ChapterIII.ExhaustionShift
public import ANNS.ChapterIII.ExhaustionPole

/-! # ANNS III.2.185. Local data for a smooth strictly plurisubharmonic function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
variable {X : Type} [TopologicalSpace X] {A : Oka.Stein.Functions X}
variable {x : X} {U W : Opens X} {L : Set X}
variable {f g : X → ℝ}
open Strict

/-- Separate ambient extensions suffice, including on a singular space. -/
structure PositiveAt (A : Oka.Stein.Functions X) (f : X → ℝ) (x : X) : Prop where
  smooth : CkAt A ∞ f x
  strict : CkStrictAt A 2 f x

theorem PositiveAt.congr (p : PositiveAt A f x) (e : f =ᶠ[𝓝 x] g) :
    PositiveAt A g x :=
  ⟨Extends.congr p.smooth e,Extends.congr p.strict e⟩

theorem add_const {n : ℕ} {v : H n → ℝ} {z : H n}
    (d : StrictAt (Plane.ofReal v) z) (B : ℝ) :
    StrictAt (Plane.ofReal (fun y => v y + B)) z := by
  apply (d.add (Plurisubharmonic.constant univ (B : WithBot ℝ)) isOpen_univ trivial).congr
  exact .of_forall fun y => by simp [Plane.ofReal,add_comm]

theorem PositiveAt.add (p : PositiveAt A f x) (B : ℝ) : PositiveAt A (fun y => f y+B) x := by
  constructor
  · obtain ⟨a,S,v,o,d,k,e⟩ := p.smooth
    exact ⟨a,S,fun z => v z+B,o,d,ContDiffOn.add k contDiffOn_const,e.fun_comp (· + B)⟩
  · obtain ⟨a,S,v,o,d,⟨k,b⟩,e⟩ := p.strict
    exact ⟨a,S,fun z => v z+B,o,d,⟨k.add contDiffOn_const,fun z hz => add_const (b z hz) B⟩,
      e.fun_comp (· + B)⟩

theorem continuous (u : ∀ x, PositiveAt A f x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => CkAt.cont (u x).smooth

theorem prepare (e : Exhausts f) (u : ∀ x, PositiveAt A f x) :
    ∃ v : X → ℝ, Exhausts v ∧ (∀ x, PositiveAt A v x) ∧ ∀ x, 5 ≤ v x := by
  obtain ⟨B,h⟩ := lower e (continuous u)
  exact ⟨_,shifted e B,fun x => (u x).add B,h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
