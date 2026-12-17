module

public import ANNS.ChapterIII.SmoothExterior

/-! # ANNS III.2.6. Positivity tested on real vectors and their J-rotates -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

/-- Type (1,1), reality and positivity on every nonzero real tangent direction. -/
def Positive (v : Alg n) : Prop :=
  (∃ M : Mat n, v = ppForm singleRow M) ∧ barAlg n v = v ∧
    ∀ u : H n, u ≠ 0 → 0 < (realize11 v ![u,I • u]).re

theorem test_real {M : Mat n} (hr : M.IsHermitian) (u : H n) :
    (realize11 (ppForm singleRow M) ![u,I • u]).re = 2 * (OneOne.h M u u).re := by
  rw [realize11_apply]
  change (omega M (realIn u) (realIn (I • u))).re = _
  rw [← J_realIn,← g_J hr,ofReal_re,g_eq]

theorem positive_iff (M : Mat n) : Positive (ppForm singleRow M) ↔ M.PosDef := by
  constructor
  · rintro ⟨_,hr,ht⟩
    have hh := (formula_95_real M).mp hr
    rw [← Matrix.transpose_transpose M]
    apply Matrix.PosDef.transpose
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨hh.transpose,?_⟩
    intro u hu
    change 0 < OneOne.h M u u
    have ht' := ht u hu
    rw [test_real hh] at ht'
    have h' := congrArg Complex.im (h_symm hh u u)
    rw [conj_im] at h'
    exact Complex.pos_iff.mpr ⟨by linarith,by linarith⟩
  · intro hp
    refine ⟨⟨M,rfl⟩,(formula_95_real M).mpr hp.isHermitian,fun u hu ↦ ?_⟩
    rw [test_real hp.isHermitian,← g_eq]
    exact g_pos hp u hu

theorem Positive.recover {v : Alg n} (hv : Positive v) : ppForm singleRow (read v) = v := by
  obtain ⟨M,rfl⟩ := hv.1
  rw [read_pp]

theorem Positive.read_pos {v : Alg n} (hv : Positive v) : (read v).PosDef :=
  (positive_iff _).mp (hv.recover.symm ▸ hv)

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
