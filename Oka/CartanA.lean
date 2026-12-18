module

public import Oka.GlobalGenerators
public import Oka.Polydisc

/-! Cartan A. A single finite list of global sections generates near any prescribed compact set.
The map from the free module indexed by all global sections is an epimorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}
variable {M : Sec.Mod D}


/-- A section over the whole space as a compatible family over all opens. -/
def asGlobal (s : Transfer.Sec M ⊤) : M.sections :=
  PresheafOfModules.sectionsMk (fun U => rst M (le_top (a := U.unop)) s)
    (by intro U W i; exact rst_rst M i.unop.le le_top _)

def GeneratesOn (M : Sec.Mod D) (U : Opens D) {J : Type} [Fintype J]
    (g : J → Transfer.Sec M ⊤) : Prop :=
  ∀ {W : Opens D}, W ≤ U → ∀ (s : Transfer.Sec M W) (p : D), p ∈ W →
    ∃ T : Opens D, ∃ k : T ≤ W, p ∈ T ∧ ∃ b : J → Sec.RingOn T,
      (∑ j, b j • rst M le_top (g j)) = rst M k s

theorem compact_theoremA (E : Exhaustion R D) (h : Coherent (Sec.OX D) M)
    {C : Set D} (hc : IsCompact C) :
    ∃ (J : Type) (_ : Fintype J) (g : J → Transfer.Sec M ⊤) (U : Opens D),
      C ⊆ U ∧ GeneratesOn M U g := by
  obtain ⟨J,fj,g,U,hu,hg⟩ := Sec.global_compact E h hc
  refine ⟨J,fj,fun j => g j (),U,hu,?_⟩
  intro W i s p hp
  obtain ⟨T,k,ht,b,hb⟩ := hg.2 i (fun _ => s) trivial p hp
  rw [Sec.cut_cut] at hb
  refine ⟨T,k,ht,b,?_⟩
  exact (Sec.combine_apply _ _ ()).symm.trans (congrFun hb ())

theorem theoremA (E : Exhaustion R D) (h : Coherent (Sec.OX D) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) := by
  apply SiteSections.freeHom_epi_of_covering_span
  intro W s p hp
  obtain ⟨J,fj,g,U,hu,hg⟩ := compact_theoremA E h (isCompact_singleton (x := p))
  let i : W ⊓ U ≤ W := inf_le_left
  obtain ⟨T,k,ht,b,hb⟩ := hg inf_le_right (rst M i s) p ⟨hp,hu (mem_singleton _)⟩
  rw [rst_rst] at hb
  refine ⟨T,homOfLE (k.trans i),?_,ht⟩
  change rst M (k.trans i) s ∈ Submodule.span (Sec.RingOn T)
    (show Set (Transfer.Sec M T) from Set.range (fun z : M.sections => z.val (op T)))
  rw [← hb]
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨asGlobal (g j),rfl⟩))

theorem polydisc_theoremA {ι : Type} [Fintype ι] {c : ι → ℂ} {r : ι → ℝ}
    {M : Sec.Mod (polydisc c r)} (h : Coherent (Sec.OX (polydisc c r)) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) :=
  theoremA (polyExhaustion _ _ _) h

theorem affine_theoremA {M : Sec.Mod (⊤ : Opens V)}
    (h : Coherent (Sec.OX (⊤ : Opens V)) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) :=
  theoremA (wholeExhaustion (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv) h

end Oka.Cartan
