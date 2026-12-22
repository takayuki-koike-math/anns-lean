module

public import ANNS.ChapterIII.GrauertIntegrals
public import ANNS.ChapterIII.GrauertSides

/-! # ANNS III.2.190. Period basis and connectedness of the compact real levels -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Hypersurface Defining LeviLeaf Plurisubharmonic.Chain Jet
variable {z : H 2} {x : T}

def periods (θ : ℝ) : Module.Basis (Fin 4) ℝ (H 2) :=
  (Pi.basisFun ℝ (Fin 4)).map (dual θ).symm.toLinearEquiv

theorem period_vector (θ : ℝ) (i : Fin 4) : periods θ i = deck θ (Pi.single i 1) := by
  apply (dual θ).injective
  rw [dual_deck]
  change dual θ ((dual θ).symm ((Pi.basisFun ℝ (Fin 4)) i)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,Pi.basisFun_apply]
  ext j
  by_cases h : j = i
  · simp [h]
  simp [Pi.single_eq_of_ne h]

theorem independent (θ : ℝ) : LinearIndependent ℝ (fun i : Fin 4 => deck θ (Pi.single i 1)) := by
  simp_rw [← period_vector]
  exact (periods θ).linearIndependent

theorem level_connected (c : ℝ) : _root_.IsConnected (level c) := by
  have e : level c = range (fun x : T => cross x c) := by
    ext x
    constructor
    · exact fun h => ⟨x,cross_level h⟩
    rintro ⟨y,rfl⟩
    rfl
  rw [e]
  apply isConnected_range
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_apply 3

theorem boundary_disconnected (p : a < b) (j : b < a+1) :
    ¬ IsPreconnected (frontier (band a b : Set T)) := by
  rw [band_frontier p j.le]
  intro h
  obtain ⟨x,hx⟩ := (level_connected a).nonempty
  obtain ⟨y,hy⟩ := (level_connected b).nonempty
  have d := Set.disjoint_left.mp (levels_disjoint p j)
  obtain ⟨v,hv,h₁,h₂⟩ := h (level a)ᶜ (level b)ᶜ (level_compact a).isClosed.isOpen_compl
    (level_compact b).isClosed.isOpen_compl
    (fun t _ => or_iff_not_imp_left.mpr fun h => (d (not_not.mp h)))
    ⟨y,Or.inr hy,fun ha => d ha hy⟩ ⟨x,Or.inl hx,d hx⟩
  exact hv.elim h₁ h₂

end ANNS.ChapterIII.GrauertTorus
