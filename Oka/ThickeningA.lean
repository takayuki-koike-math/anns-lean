module

public import Oka.NilpotentGeneration

/-! Theorem A for a locally nilpotent thickening of a Stein space.
Global lifts of a finite generating tuple for the reduction generate near the same compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


def asSection (s : Sec M ⊤) : M.sections :=
  PresheafOfModules.sectionsMk (fun U => rst M (le_top (a := U.unop)) s)
    (by intro U W i; exact rst_rst M i.unop.le le_top _)

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
include D

theorem compact_theoremA (H : IsStein A) (hm : Coherent R M)
    {K : Set X} (hk : IsCompact K) :
    ∃ (J : Type) (_ : Fintype J) (g : J → Sec M ⊤) (U : Opens X),
      K ⊆ U ∧ Generates M (fun j => rst M (le_top (a := U)) (g j)) := by
  obtain ⟨J,fj,b,U,hu,hb⟩ := H.compact_theoremA (D.graded_coherent hm) hk
  choose g hg using fun j => D.global_lift H hm (b j)
  refine ⟨J,fj,g,U,hu,D.generate ?_⟩
  intro W i s p hp
  obtain ⟨T,k,ht,c,hc⟩ := hb i s p hp
  refine ⟨T,k,ht,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c,?_⟩⟩
  simp only [D.q_res,hg,rst_rst]
  exact hc

theorem theoremA (H : IsStein A) (hm : Coherent R M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) := by
  apply SiteSections.freeHom_epi_of_covering_span
  intro W s p hp
  obtain ⟨J,fj,g,U,hu,hg⟩ := D.compact_theoremA H hm (isCompact_singleton (x := p))
  let i : W ⊓ U ≤ W := inf_le_left
  obtain ⟨T,k,ht,b,hb⟩ := hg.expand inf_le_right (rst M i s) p ⟨hp,hu (mem_singleton _)⟩
  simp only [rst_rst] at hb
  refine ⟨T,homOfLE (k.trans i),?_,ht⟩
  change rst M (k.trans i) s ∈ Submodule.span (Coeff R T)
    (show Set (Sec M T) from Set.range (fun z : M.sections => z.val (op T)))
  rw [← hb]
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨asSection (g j),rfl⟩))

end Oka.Stein.Thickening
