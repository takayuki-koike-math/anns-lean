module

public import ANNS.ChapterIII.ComplexManifold
public import Oka.SolvedRelations

/-! # ANNS III.2.5. Section isomorphisms on an open chart -/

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

def up (V : Opens Y) : Opens X := ⟨f '' (V : Set Y),hf.isOpenMap _ V.isOpen⟩

def down (U : Opens X) : Opens Y := ⟨f ⁻¹' (U : Set X),U.isOpen.preimage hf.continuous⟩

theorem up_mono (i : T ≤ V) : up f hf T ≤ up f hf V := image_mono i

theorem cut (U : Opens X) : up f hf (down f hf U) ≤ U := image_preimage_subset f U

theorem lift (j : W ≤ up f hf V) : down f hf W ≤ V := by
  intro y hy
  obtain ⟨z,hz,e⟩ := j hy
  exact hf.injective e ▸ hz

structure Sections (R : RingSheaf X) (S : RingSheaf Y) where
  push : ∀ V : Opens Y, Coeff S V ≃+* Coeff R (up f hf V)
  natural : ∀ {T V : Opens Y} (i : T ≤ V) (b : Coeff S V),
    push T (ρ S i b) = ρ R (up_mono f hf i) (push V b)

variable {f hf} (e : Sections f hf R S)

def Sections.pull (U : Opens X) (s : Coeff R U) : Coeff S (down f hf U) :=
  (e.push _).symm (ρ R (cut f hf U) s)

theorem Sections.push_pull (s : Coeff R U) (j : T ≤ down f hf U) :
    e.push T (ρ S j (e.pull U s)) =
    ρ R ((up_mono f hf j).trans (cut f hf U)) s := by
  rw [e.natural,Sections.pull,RingEquiv.apply_symm_apply,Oka.Transfer.rr]

/-- An equality in a local model is tested on the image open, including empty tuples. -/
theorem Sections.equation {I : Type} [Fintype I] (s : I → Coeff R U)
    (j : V ≤ down f hf U) (a : I → Coeff S V) :
    Equation (SheafOfModules.unit S) (fun i ↦ e.pull U (s i)) j a ↔
    Equation (SheafOfModules.unit R) s ((up_mono f hf j).trans (cut f hf U))
      (fun i ↦ e.push V (a i)) := by
  change (∑ i, a i * ρ S j (e.pull U (s i))) = 0 ↔
    (∑ i, e.push V (a i) * ρ R ((up_mono f hf j).trans (cut f hf U)) (s i)) = 0
  rw [← (e.push V).injective.eq_iff,map_zero,map_sum]
  simp only [map_mul,e.push_pull]

end Window

end ANNS.ChapterIII.ComplexGeometry
