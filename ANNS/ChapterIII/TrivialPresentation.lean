module

public import ANNS.ChapterIII.BundleOperator
public import Mathlib.Topology.VectorBundle.Constructions

/-! # ANNS III.2.11–13. Trivial bundles and the matrix criterion for morphisms -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

namespace ProductBundle

def data (X : Type) [TopologicalSpace X] (r : ℕ) :
    CousinData.Atlas Unit X (TotalSpace (H r) (Trivial X (H r)))
      (ComplexGL r) (H r) (π (H r) (Trivial X (H r))) where
  trivialization _ := Trivial.trivialization X (H r)
  cover x := ⟨(),mem_univ x⟩
  transition _ _ _ := 1
  continuousOn_transition _ _ := continuousOn_const
  transition_formula i j x _ _ v := by
    rw [one_smul]
    rfl

theorem hol (A : Atlas X) (r : ℕ) : Transitions A (data X r) :=
  fun _ _ _ _ _ a b ↦ good_const ((1 : ComplexGL r).val a b)

def bundle (A : Atlas X) (r : ℕ) : Presentation A (Trivial X (H r)) r :=
  Presentation.ofTransitions (hol A r) fun _ ↦ Trivial.trivialization.isLinear ℂ X (H r)

theorem read (A : Atlas X) (r : ℕ) (i : (bundle A r).I) (x : X) :
    (bundle A r).read i x = LinearMap.id := Trivial.linearMapAt_trivialization ℂ X (H r) x

theorem write (A : Atlas X) (r : ℕ) (i : (bundle A r).I) (x : X) :
    (bundle A r).write i x = LinearMap.id := Trivial.symmₗ_trivialization ℂ X (H r) x

theorem good_iff {f : X → H r} :
    (bundle A r).Good f x ↔ A.Good f x := by
  rw [(bundle A r).good_iff (i := ()) (mem_univ x)]
  simp only [read, LinearMap.id_apply]

theorem map_iff {b : X → H r →ₗ[ℂ] H s} :
    (bundle A r).IsMap (bundle A s) b ↔
      ∀ x, A.Good (fun z ↦ (b z).toContinuousLinearMap) x := by
  have he : (bundle A r).operator (bundle A s) b () () =
      fun z ↦ (b z).toContinuousLinearMap := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [Presentation.operator_apply,read,write]
    rfl
  constructor
  · intro hb x
    rw [← he]
    exact (bundle A r).operator_good (bundle A s) ((bundle A r).compatible _ hb)
      (mem_univ x) (mem_univ x)
  · intro h
    exact (bundle A r).of_operators (bundle A s) fun x ↦
      ⟨(),(),mem_univ x,mem_univ x,he.symm ▸ h x⟩

end ProductBundle

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
