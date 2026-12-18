module

public import ANNS.ChapterIII.PrincipalSections

/-! # ANNS III.2.60. Local equations of arbitrary hypersurfaces and full equality of ideal sheaves -/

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

namespace LocalEquation

open AnalyticGeometry.Codimension

theorem away (ha : AnalyticSubset R A) (hx : x ∉ A) :
    ∃ U : Opens R.space, x ∈ U ∧ Generates (vanishing R A) (U := U) 1 := by
  let U : Opens R.space := ⟨Aᶜ,(analytic_closed ha).isOpen_compl⟩
  refine ⟨U,hx,fun p ↦ ?_⟩
  rw [(vanishing R A).off_support (by rw [support_vanishing ha]; exact p.property),map_one,
    Ideal.span_singleton_one]

theorem exists_generator (ha : Hypersurface R A) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ ∃ f : Sections R.space U,
      Generates (vanishing R A) f ∧ (x ∉ A → f = 1) := by
  by_cases hx : x ∈ A
  · obtain ⟨a,_,e⟩ := Branches.principal ha x
    have hf := (theorem_2_163 (example_2_31_i ha.1) ha.2.1).1
    obtain ⟨U,hu,s,_,hg⟩ := neighborhood (((vanishing R A).finite_iff).mp hf x) e
    exact ⟨U,hu,s,hg,fun h ↦ (h hx).elim⟩
  obtain ⟨U,hu,hU⟩ := away ha.2.1 hx
  exact ⟨U,hu,1,hU,fun _ ↦ rfl⟩

/-- The ideal equality holds on every subopen of the chosen neighborhood.
The product statement holds at every point of the hypersurface in it. -/
theorem proposition_2_60 (ha : Hypersurface R A) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ ∃ f : Sections R.space U,
      Generates (vanishing R A) f ∧ Regular R f ∧
      (∀ (V : Opens R.space) (i : V ≤ U), (vanishing R A).onOpen V = Ideal.span {cut i f}) ∧
      (∀ p : U, p.val ∈ A ↔ R.value p f = 0) ∧
      (∀ p : U, p.val ∈ A → Branches.ReducedProduct R A p.val (germAt R p.property f)) ∧
      (x ∉ A → f = 1) := by
  obtain ⟨U,hu,f,hf,he⟩ := exists_generator ha x
  exact ⟨U,hu,f,hf,hf.regular ha,fun _ i ↦ hf.on_open (hf.regular ha) i,hf.zeros ha.2.1,
    fun p hp ↦ Branches.reduced_product ha hp (hf p),he⟩

theorem overlap (ha : Hypersurface R A) {f : Sections R.space U} {g : Sections R.space V}
    (hf : Generates (vanishing R A) f) (hg : Generates (vanishing R A) g)
    (i : W ≤ U) (j : W ≤ V) : Associated (cut i f) (cut j g) :=
  (hf.cut_section i).associated ((hf.regular ha).cut_section i) (hg.cut_section j)

end LocalEquation

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
