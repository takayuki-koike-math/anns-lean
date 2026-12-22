module

public import ANNS.ChapterIII.BumpFiniteHull

/-! # ANNS III.2.181. Approximation with finitely many marked exterior values -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.Convexity
variable {D : Set X} (h : IsStein A)
include a h

/-- Approximation at a finite set of exterior points can be imposed
    simultaneously with approximation on a compact in a Runge open set. -/
theorem approximate_with_points (k : IsCompact K) (i : A.hull K ⊆ U)
    (d : D.Finite) (j : Disjoint (U : Set X) D) {u : X → ℂ}
    (l : Hol A U u) (g : X → ℂ) (p : 0 < r) :
    ∃ s : A.Global, (∀ x ∈ K, ‖A.val s x - u x‖ ≤ r) ∧
      ∀ x ∈ D, ‖A.val s x - g x‖ ≤ r := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨t,e⟩ := (interpolation_iff a).mp h _ d.isClosed d.isDiscrete (fun x => g x.val)
  obtain ⟨P,Q,o,m,z,y,b⟩ := normal_separation (h.convex K k).isClosed d.isClosed (j.mono_left i)
  let L : Opens X := ⟨P ∩ U,o.inter U.isOpen⟩
  let R : Opens X := ⟨Q,m⟩
  let w (x : X) := if x ∈ P then u x else A.val t x
  have c : Hol A (L ⊔ R) w := by
    apply hol_local
    intro x hx
    rcases (show x ∈ L ∨ x ∈ R from hx) with t₁|t₂
    · exact ⟨L,le_sup_left,t₁,(l.mono (show L ≤ U from inter_subset_right)).congr
        fun _ h => (ite_eq_left h.1).symm⟩
    exact ⟨R,le_sup_right,t₂,((hol_global t).mono (le_top (a := R))).congr
      fun _ h => (ite_eq_right (show _ ∉ P from fun a => Set.disjoint_left.mp b a h)).symm⟩
  have f : A.hull (K ∪ D) ⊆ (L ⊔ R : Opens X) := by
    intro x hx
    rcases hull_finite a h k d hx with l|l
    · exact Or.inl ⟨z l,i l⟩
    exact Or.inr (y l)
  obtain ⟨s,v⟩ := approximate a h.convex (k.union d.isCompact) f c p
  refine ⟨s,fun x hx => ?_,fun x hx => ?_⟩
  · have f₁ := v x (Or.inl hx)
    rwa [show w x = u x from ite_eq_left (z (A.sub_hull K hx))] at f₁
  have f₂ := v x (Or.inr hx)
  have f₃ : w x = g x := (ite_eq_right (show x ∉ P from
    fun a => Set.disjoint_left.mp b a (y hx))).trans (e ⟨x,hx⟩)
  rwa [f₃] at f₂

end ANNS.ChapterIII.Bumping.Runge
