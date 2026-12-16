module

public import ANNS.ChapterIII.RelationCoordinates
public import ANNS.ChapterIII.UniformRelations
public import ANNS.ChapterIII.OkaFirst

/-! # ANNS III.1.36, 37 and 41. Explicit simultaneous generators -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open Slice
open Oka.Transfer (Equation)

theorem LocallyFinitelyGenerated.finite (h : LocallyFinitelyGenerated M) (p : X) :
    Module.Finite (ringAt R p) (fiber M p) := by
  obtain ⟨U,hp,_,s,hs⟩ := h p
  apply Module.Finite.of_fg_top
  rw [← hs p hp]
  exact Submodule.fg_span (Set.finite_range _)

theorem Coherent.finite (h : Coherent M) (p : X) :
    Module.Finite (ringAt R p) (fiber M p) := h.1.finite p

variable [Fintype I]

theorem Coherent.finite_relations (h : Coherent M) (s : I → Sec M U) (p : U) :
    Module.Finite (ringAt (ring R U) p) (germRelations s p) := by
  classical
  let _ := (h.relations s).finite p
  exact Module.Finite.of_surjective (relationCoordinates s p).toLinearMap
    (relationCoordinates s p).surjective

variable [DecidableEq I]

def StalkGenerators (M : SheafOfModules.{0} R) (s : I → Sec M U) : Prop :=
  ∀ p : U, ∃ (D : Opens U), p ∈ D ∧ ∃ (m : ℕ) (G : Fin m → I → Coeff (ring R U) D),
    (∀ j, Equation M s (up D).hom.le (G j)) ∧
    ∀ (x : U) (h : x ∈ D) (a : I → ringAt (ring R U) x), a ∈ germRelations s x →
      ∃ b : Fin m → ringAt (ring R U) x, ∀ u, ∑ j, b j * germR (ring R U) h (G j u) = a u

theorem relation_span_coordinates {L : Type} [Fintype L]
    (s : I → Sec M U) {D : Opens U} {p : U} (h : p ∈ D)
    (t : L → Sec (Relations M s) D) (b : L → ringAt (ring R U) p) (u : I) :
    (relationCoordinates s p (∑ l, b l • germ (Relations M s) h (t l))).val u =
      ∑ l, b l * germR (ring R U) h ((relationsOn s D (t l)).val u) := by
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Finset.sum_apply, Pi.smul_apply,relationCoordinates_germ,smul_eq_mul]

/-- Precise coordinate form of the local generation condition. In particular,
a pointwise finiteness assertion does not occur on the right in isolation. -/
theorem relations_iff_coordinates (s : I → Sec M U) :
    LocallyFinitelyGenerated (Relations M s) ↔ StalkGenerators M s := by
  constructor
  · intro h p
    obtain ⟨D,hp,m,t,ht⟩ := h p
    refine ⟨D,hp,m,fun j ↦ (relationsOn s D (t j)).val,
      fun j ↦ (relationsOn s D (t j)).property,fun x hx a ha ↦ ?_⟩
    obtain ⟨b,hb⟩ := (spans_iff t).mp ht x hx ((relationCoordinates s x).symm ⟨a,ha⟩)
    refine ⟨b,fun u ↦ ?_⟩
    rw [← relation_span_coordinates s hx t b u,hb,LinearEquiv.apply_symm_apply]
  · intro h p
    obtain ⟨D,hp,m,G,hG,gen⟩ := h p
    let t (j : Fin m) := (relationsOn s D).symm ⟨G j,hG j⟩
    refine ⟨D,hp,m,t,(spans_iff t).mpr (fun x hx y ↦ ?_)⟩
    obtain ⟨b,hb⟩ := gen x hx _ (relationCoordinates s x y).property
    refine ⟨b,(relationCoordinates s x).injective (Subtype.ext (funext fun u ↦ ?_))⟩
    rw [relation_span_coordinates]
    simpa only [t, Equiv.apply_symm_apply] using hb u

end ANNS.ChapterIII.Coherence

namespace ANNS.ChapterIII
open Coherence

/-- The relation modules on one common neighbourhood, via II.3.58. -/
theorem theorem_1_41_stalk_relations {n : ℕ} (Ω : Opens (Fin n → ℂ))
    (V : Opens Ω) {q : ℕ} (s : Fin q → Coeff (holomorphicSheaf Ω) V) :
    StalkGenerators (SheafOfModules.unit (holomorphicSheaf Ω)) (U := V) s :=
  (relations_iff_coordinates _).mp (theorem_1_41_relations Ω V s)

/-- The same conclusion using the ambient stalks on Ω. -/
theorem theorem_1_41_uniform {n : ℕ} (Ω : Opens (Fin n → ℂ))
    (V : Opens Ω) {I : Type} [Fintype I] (s : I → Coeff (holomorphicSheaf Ω) V) :
    UniformRelations (SheafOfModules.unit (holomorphicSheaf Ω)) (U := V) s :=
  (theorem_1_41 n Ω).uniform s

end ANNS.ChapterIII
