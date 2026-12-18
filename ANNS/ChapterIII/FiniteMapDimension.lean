module

public import ANNS.ChapterIII.DimensionOfFiniteStalk

/-! # ANNS III.2.54. Dimension comparison and the maximum over a fibre of a finite surjection -/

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

namespace FiniteDimension

open Dimension
open Atlas.Ramification (FiniteMap)
open Oka.Transfer (pre pre_le Fiber FiniteOver)
open scoped ENat

variable (f : R ⟶ T) {Y : Opens T.space} {y : T.space}

theorem kernel_in_prime (kT : IsComplexSpace T) (hf : FiniteMap f)
    (hs : Function.Surjective f.val.base) {P : Ideal (LocalRing T y)} (hp : P.IsPrime) :
    ∃ u : Fiber (base f) y, kernelAt f y u ≤ P := by
  let := ((finite_over f hf).finite y).fintype
  have hi : Finset.univ.inf (kernelAt f y) ≤ P := by
    intro z hz
    have hn := detect f kT hf hs z (fun u ↦
      (Finset.inf_le (Finset.mem_univ u) : Finset.univ.inf (kernelAt f y) ≤ kernelAt f y u) hz)
    exact ((Ideal.radical_mono (bot_le : (⊥ : Ideal (LocalRing T y)) ≤ P)).trans_eq
      hp.radical) hn
  obtain ⟨u,_,hu⟩ := hp.inf_le'.mp hi
  exact ⟨u,hu⟩

theorem maximum (h : IsComplexSpace R) (kT : IsComplexSpace T) (hf : FiniteMap f)
    (hs : Function.Surjective f.val.base) (y : T.space) :
    IsGreatest (localDim R '' Fiber (base f) y) (localDim T y) := by
  let := kT.noetherian y
  obtain ⟨P,hP⟩ := (formula_159 (LocalRing T y)).2.1
  obtain ⟨u,hu⟩ := kernel_in_prime f kT hf hs P.property.1.1
  have hj : localDim R u.val ≤ localDim T y :=
    (pointwise f h kT hf u.val).trans_eq (congrArg (localDim T) u.property)
  refine ⟨⟨u.val,u.property,le_antisymm hj ?_⟩,?_⟩
  · rw [local_dimension f h kT hf u.val u.property]
    exact hP.ge.trans (quotient_anti _ hu)
  rintro _ ⟨x,hx,rfl⟩
  exact (pointwise f h kT hf x).trans_eq (congrArg (localDim T) hx)

theorem lemma_2_54 (h : IsComplexSpace R) (kT : IsComplexSpace T) (hf : FiniteMap f) :
    dim R ≤ dim T ∧ (Function.Surjective f.val.base → dim R = dim T) := by
  refine ⟨dim_le f h kT hf,fun hs ↦ le_antisymm (dim_le f h kT hf) (iSup_le fun y ↦ ?_)⟩
  obtain ⟨x,_,he⟩ := (maximum f h kT hf hs y).1
  exact he.ge.trans (local_le R x)

end FiniteDimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
