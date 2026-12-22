module

public import ANNS.ChapterIII.UnitaryFlatDual
public import ANNS.ChapterIII.CurveChart

/-! # ANNS III.2.123. Rank one means locally constant scalars of modulus one in the actual section rings -/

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

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Flat
variable {M : Modules.Mod X.space.toRingedSpace}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
set_option maxHeartbeats 1920000

open scoped Matrix ComplexConjugate

theorem one_by_one (z : ℂ) (h : ‖z‖ = 1) :
    (fun _ _ : Fin 1 ↦ z : Matrix (Fin 1) (Fin 1) ℂ) ∈ unitaryGroup (Fin 1) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  apply Matrix.ext
  intro i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0,
    Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq]
  change z * conj z = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

theorem line_iff (g : Mat X 1 D) :
    OnOverlap X g ↔ ∀ x : D, ∃ (V : Opens X.space) (_ : x.val ∈ V) (k : V ≤ D)
      (z : ℂ), ‖z‖ = 1 ∧ (resGL k g).val 0 0 = constant X V z := by
  constructor
  · intro h x
    obtain ⟨V,hx,k,u,hu⟩ := h x
    exact ⟨V,hx,k,u.val 0 0,Hypersurface.unitary_one u,hu 0 0⟩
  · intro h x
    obtain ⟨V,hx,k,z,hz,he⟩ := h x
    refine ⟨V,hx,k,⟨_,one_by_one z hz⟩,?_⟩
    intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact he

end Flat

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
