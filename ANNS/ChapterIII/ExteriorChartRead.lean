module

public import ANNS.ChapterIII.HolomorphicWords
public import ANNS.ChapterIII.HolomorphicOmega
public import ANNS.ChapterIII.CanonicalTransition

/-! # ANNS III.2.17. The holomorphic exterior power in a coordinate chart. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

def exteriorRead (p : ℕ) (z x : X) : (forms h p).V x →ₗ[ℂ] Bidegree.Alg n :=
  (fromCoordinates n p).comp ((forms h p).data.read z x)

theorem exteriorRead_eq (z : X) (hz : x ∈ (h.coord z).source) (v : (forms h p).V x) :
    exteriorRead h p z x v = includeHol n p
      (exteriorPower.map p ((cotangent h).data.read z x) v) := by
  rw [exteriorRead,LinearMap.comp_apply,
    (Exterior.coordinates (cotangent h).data p).read_eq (i := z) hz]
  exact congrArg (includeHol n p) ((Exterior.pack n p).symm_apply_apply _)

theorem read_covector (z w : X) (hz : x ∈ (h.coord z).source) (hw : x ∈ (h.coord w).source)
    (v : (cotangent h).V x) :
    (cotangent h).data.read z x v =
      (cotangent h).data.read w x v ᵥ* Jacobian.hol (h.coord w ∘ (h.coord z).symm) (h.coord z x) := by
  have e := (cotangent h).data.transition_apply (i := z) (j := w) hz hw
    ((cotangent h).data.read w x v)
  rw [(cotangent h).data.write_read (i := w) hw,cotangent_change h z w hz hw,
    Matrix.mulVec_transpose] at e
  exact e.symm

open exteriorPower in
theorem exteriorRead_change (z w : X) (hz : x ∈ (h.coord z).source) (hw : x ∈ (h.coord w).source)
    (v : (forms h p).V x) :
    exteriorRead h p z x v =
      Bidegree.back (Jacobian.hol (h.coord w ∘ (h.coord z).symm) (h.coord z x))
        (exteriorRead h p w x v) := by
  rw [exteriorRead_eq h z hz,exteriorRead_eq h w hw]
  have hv : v ∈ Submodule.span ℂ (Set.range (ιMulti ℂ p (M := (cotangent h).V x))) := by
    rw [ιMulti_span]
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,rfl⟩ := hv
    rw [map_apply_ιMulti,map_apply_ιMulti,includeHol_pure,includeHol_pure,back_word]
    exact congrArg (word .hol) (funext fun i ↦ read_covector h z w hz hw (a i))
  | zero => simp only [map_zero]
  | add _ _ _ _ hu hv => simp only [map_add,hu,hv]
  | smul _ _ _ hv => simp only [map_smul,hv]

end Tangent


end ANNS.ChapterIII.ComplexGeometry
