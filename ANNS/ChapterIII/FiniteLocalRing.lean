module

public import ANNS.ChapterIII.DirectGenerators
public import ANNS.ChapterIII.IntegralDimension

/-! # ANNS III.2.54. A finite holomorphic map induces module-finite maps on ANNS local rings -/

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

theorem finite_local (h : IsComplexSpace R) (kT : IsComplexSpace T)
    (hf : FiniteMap f) (x : R.space) :
    letI := (localMap f x).toAlgebra
    Module.Finite (LocalRing T (f.val.base x)) (LocalRing R x) := by
  let := (localMap f x).toAlgebra
  obtain ⟨K,hK,b,hb⟩ := coefficients f h kT hf x
  let e := Fintype.equivFin K
  apply Oka.Third.finite_sum_span (b ∘ e.symm)
  intro z
  obtain ⟨a,ha⟩ := hb z
  refine ⟨a ∘ e.symm,?_⟩
  rw [← ha,← e.symm.sum_comp (fun i ↦ localMap f x (a i) * b i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.smul_def,RingHom.algebraMap_toAlgebra]
    rfl

end FiniteDimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
