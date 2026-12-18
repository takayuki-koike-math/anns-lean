module

public import ANNS.ChapterIII.ConeModel
public import ANNS.ChapterIII.MixedDimension

/-! # ANNS III.2.68. Pure dimension two for the cone with its reduced structure -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open Along Principal Branches

theorem zero_locus : cone = zerosOf A.object equation := by
  ext p
  rw [mem_zerosOf]
  have e : A.object.value (U := ⊤) ⟨p,trivial⟩ equation = p 0 * p 1 - p 2 ^ 2 :=
    Atlas.value equation ⟨p,trivial⟩
  rw [e,sub_eq_zero]
  rfl

theorem nonzero : (equation : Sections A.object.space ⊤) ≠ 0 := by
  intro he
  let w : H 3 := ![1,1,0]
  have h : w ∈ cone := (congrArg (w ∈ ·) zero_locus).mpr (by
    rw [mem_zerosOf,he,map_zero])
  change (1 : ℂ) * 1 = 0 ^ 2 at h
  norm_num at h

theorem cone_dim (p : J.base) : localDim X p = 2 := by
  let : PreconnectedSpace A.object.space := inferInstanceAs (PreconnectedSpace (H 3))
  let F := Family.ofSection A.object equation
  have hp : p.val ∈ zeros F := zero_locus.le (support.le p.property)
  have hm : ModeledAt A.object p.val 3 := A.pure_iff.mpr (plain_pure 3) p.val
  have e : localDim X p + 1 = (3 : ℕ) := by
    rw [show localDim X p = ofGerm A.object p.val (setGerm A.object p.val cone) from
      Mixed.ambient_dim cone p,zero_locus,zerosOf,zeros_germ (example_2_31_i A.manifold)]
    exact hypersurface_germ _ hm _ (ofSection_ne A.manifold nonzero p.val)
      ((A.object.germValue_eq_zero _ _).mpr hp)
  obtain ⟨k,hk⟩ := local_finite space p
  rw [hk] at e ⊢
  have hn : k+1 = 3 := by exact_mod_cast e
  rw [show k = 2 by omega]
  norm_num

theorem pure : Pure X 2 :=
  ⟨⟨vertex⟩,fun p ↦ (cone_dim p).trans (by norm_num)⟩

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
