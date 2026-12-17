module

public import ANNS.ChapterIII.SectionWindow

/-! # ANNS III.2.5. Transport of relation generators along an arbitrary chart isomorphism -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Coherence
open Oka.Transfer (Equation ρ Solved)

namespace Window

variable {R : RingSheaf X} {S : RingSheaf Y} (f : Y → X) (hf : Topology.IsOpenEmbedding f)
    {U W : Opens X} {V T : Opens Y}

variable {f hf} (e : Sections f hf R S)

include e in
/-- Descent of local generators. The source may have different dimension in every window. -/
theorem Sections.solved (h : CoherentRing S) {I : Type} [Fintype I]
    (s : I → Coeff R U) (y : Y) (hy : f y ∈ U) :
    Solved R U (f y) I (fun j ↦ Equation (SheafOfModules.unit R) s j) := by
  obtain ⟨V,j,hyV,L,fl,g,hg,gen⟩ := Oka.Transfer.solved (SheafOfModules.unit S)
    (down f hf U) ((coherentRing_iff_oka _).mp h) (fun i ↦ e.pull U (s i)) y hy
  let v := (up_mono f hf j).trans (cut f hf U)
  refine ⟨up f hf V,v,⟨y,hyV,rfl⟩,L,fl,fun l i ↦ e.push V (g l i),
    fun l ↦ (e.equation s j (g l)).mp (hg l),?_⟩
  intro W k a ha x hx
  obtain ⟨z,_,rfl⟩ := k hx
  let w := lift f hf k
  have h' : Equation (SheafOfModules.unit S) (fun i ↦ e.pull U (s i)) (w.trans j)
      (fun i ↦ e.pull W (a i)) := by
    apply (e.equation s (w.trans j) _).mpr
    simp only [Sections.pull,RingEquiv.apply_symm_apply]
    exact Oka.Transfer.Equation.restrict _ ha (cut f hf W)
  obtain ⟨T,m,hz,b,hb⟩ := gen (down f hf W) w _ h' z hx
  refine ⟨up f hf T,(up_mono f hf m).trans (cut f hf W),⟨z,hz,rfl⟩,fun l ↦ e.push T (b l),?_⟩
  intro i
  have he := congrArg (e.push T) (hb i)
  rw [map_sum,e.push_pull] at he
  simp only [map_mul,e.natural] at he
  exact he

theorem coherent_of_cover (h : ∀ p : X, ∃ (Y : Type) (_ : TopologicalSpace Y)
    (S : RingSheaf Y) (f : Y → X) (hf : Topology.IsOpenEmbedding f),
      p ∈ range f ∧ Nonempty (Sections f hf R S) ∧ CoherentRing S) :
    CoherentRing R := by
  apply (coherentRing_iff_oka R).mpr
  refine ⟨Oka.SiteSections.unit_isFiniteType _,?_⟩
  intro U n φ
  apply Oka.Transfer.kernel_of_solved
  intro p hp
  obtain ⟨Y,t,S,f,hf,⟨y,rfl⟩,⟨e⟩,hs⟩ := h p
  exact e.solved hs _ y hp

end Window

end ANNS.ChapterIII.ComplexGeometry
