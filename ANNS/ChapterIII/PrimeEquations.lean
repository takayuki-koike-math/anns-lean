module

public import ANNS.ChapterIII.BranchCodimension
public import ANNS.ChapterI.PrimeCodimension

/-! # ANNS III.2.60. Prime equations for each local branch via I.5.19 and III.2.5 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Branches

open AnalyticGeometry.Codimension Dimension
open scoped ENat

variable {P Q Z : SetGerm R x}

theorem prime_equation (ha : Hypersurface R A) (hx : x ∈ A)
    (hp : Component R x (setGerm R x A) P) :
    ∃ p : LocalRing R x, Prime p ∧ germIdeal R x P = Ideal.span {p} := by
  obtain ⟨hn,hd,hu⟩ := (corollary_2_5 ha.1).2 x
  have h := example_2_31_i ha.1
  have hi := hp.1.prime h
  have he := component_dim h (Weil.constant_manifold ha.1) ha.2.1 ha.2.2 hx hp
  rw [Nat.cast_one] at he
  obtain ⟨p,_,h0,hp'⟩ := (ANNS.ChapterI.theorem_5_19 _).mpr he
  rw [hp'] at hi
  exact ⟨p,(Ideal.span_singleton_prime (mem_nonZeroDivisors_iff_ne_zero.mp h0)).mp hi,hp'⟩

/-- A germ vanishes on a union if and only if it vanishes on every branch. -/
theorem mem_all (h : IsComplexSpace R) (ha : Analytic R x P) (f : LocalRing R x) :
    f ∈ germIdeal R x P ↔ ∀ Q ∈ components h ha, f ∈ germIdeal R x Q := by
  simp only [← le_single h]
  exact ⟨fun e Q he ↦ ((mem_components h ha).mp he).2.1.trans e,fun e ↦
    (decompose h ha).ge.trans (Finset.sup_le e)⟩

abbrev Factors (ha : Hypersurface R A) (x : R.space) :=
  ↥(components (example_2_31_i ha.1) (analytic_all.mp ha.2.1 x))

theorem factors_iff (ha : Hypersurface R A) :
    P ∈ components (example_2_31_i ha.1) (analytic_all.mp ha.2.1 x) ↔
      Component R x (setGerm R x A) P := mem_components _ _

theorem factorization (ha : Hypersurface R A) (hx : x ∈ A) :
    ∃ p : Factors ha x → LocalRing R x,
      (∀ i, Prime (p i) ∧ germIdeal R x i.val = Ideal.span {p i}) ∧
      Pairwise (fun i j ↦ ¬ Associated (p i) (p j)) := by
  have h := example_2_31_i ha.1
  choose p hp hg using fun i : Factors ha x ↦ prime_equation ha hx ((factors_iff ha).mp i.property)
  refine ⟨p,fun i ↦ ⟨hp i,hg i⟩,?_⟩
  intro i j hne he
  apply hne
  apply Subtype.ext
  apply eq_of_ideals h ((factors_iff ha).mp i.property).1.1 ((factors_iff ha).mp j.property).1.1
  have := (corollary_2_5 ha.1).2 x |>.2.1
  rw [hg,hg,Ideal.span_singleton_eq_span_singleton]
  exact he

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
