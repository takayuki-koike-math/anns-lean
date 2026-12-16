module

public import ANNS.ChapterII.CompactFrechetScalar

/-! # II.3.118. Independence for sequences cofinal among covers

Fix the topological vector spaces of sections. If both presentations are
cofinal among covers, the identity on the central cohomology lifts to a
linear homeomorphism between their locally convex direct limits.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)
variable (R : ℕ → Along.Stage Z F) (k : ∀ m, Along.Smaller (R (m+1)) (R m))
    [Trace.PointSeparated Z] (hZ : IsCompact Z) (hp : Along.CoverCofinal P) (hr : Along.CoverCofinal R)

def changeSequence : Limit P h n ≃ₗ[ℂ] Limit R k n := by
  let e := (centerEquiv P h n hZ hp).trans (centerEquiv R k n hZ hr).symm
  have he (x : Limit P h n) : toCenter R k n (e x) = toCenter P h n x :=
    (centerEquiv R k n hZ hr).apply_symm_apply _
  refine { e with map_smul' := ?_ }
  intro z x
  change e (z • x) = z • e x
  apply (center_bijective R k n hZ hr).1
  rw [he,toCenter_smul,toCenter_smul,he]

theorem changeSequence_center (x : Limit P h n) :
    toCenter R k n (changeSequence P h n R k hZ hp hr x) = toCenter P h n x :=
  (centerEquiv R k n hZ hr).apply_symm_apply _

theorem changeSequence_leg (i j : ℕ) (r : Refinement (P i).family (R j).family)
    (x : term P n i) :
    changeSequence P h n R k hZ hp hr (leg P h n i x) = leg R k n j (pullQ F r n x) := by
  apply (center_bijective R k n hZ hr).1
  rw [changeSequence_center,toCenter_leg,toCenter_leg]
  symm
  change kappa _ n ((Trace.tr_cover_iff Z (R j).family).mpr (R j).covers)
    (Trace.onCoh Z F _ n (cechEquiv F (R j).family n (pullQ F r n x))) = _
  rw [cechEquiv_pull,Trace.onCoh_pull]
  exact kappa_refine (Trace.refine Z r) ((Trace.tr_cover_iff Z (P i).family).mpr (P i).covers) _ _

theorem continuous_change : Continuous (changeSequence P h n R k hZ hp hr) := by
  apply (final_topology P h n (changeSequence P h n R k hZ hp hr).toLinearMap).mpr
  intro i
  obtain ⟨j,⟨r⟩⟩ := hr (P i).family (P i).covers
  exact ((continuous_leg R k n j).comp (pullQ F r n).continuous).congr
    (fun x ↦ (changeSequence_leg P h n R k hZ hp hr i j r x).symm)

def canonicalHomeo : Limit P h n ≃L[ℂ] Limit R k n where
  toLinearEquiv := changeSequence P h n R k hZ hp hr
  continuous_toFun := continuous_change P h n R k hZ hp hr
  continuous_invFun := continuous_change R k n P h hZ hr hp

theorem canonicalHomeo_center (x : Limit P h n) :
    toCenter R k n (canonicalHomeo P h n R k hZ hp hr x) = toCenter P h n x :=
  changeSequence_center P h n R k hZ hp hr x

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
