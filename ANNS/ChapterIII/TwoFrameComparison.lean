module

public import ANNS.ChapterIII.DivisorTransition

/-! # ANNS III.2.66. Two line modules on a two-open cover are determined by the one transition -/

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

namespace PointOnLine

open Descent OrderedCech OrderedCech.Comparison

variable {X : RingedSpace.{0}} {U : Fin 2 → Opens X} {A B : Modules.Mod X}
    (a : ∀ i, Descent.Frame A (U i)) (b : ∀ i, Descent.Frame B (U i))

theorem self (i : Fin 2) {W : Opens X} (hi : W ≤ U i) :
    Descent.Frame.trans (a i) (a i) hi hi = 1 :=
  Units.ext (Descent.Frame.val_vec _ _ _)

theorem two_frame_iso (hc : iSup U = ⊤)
    (he : ∀ (W : Opens X) (i : W ≤ U 1) (j : W ≤ U 0),
      Descent.Frame.trans (a 1) (a 0) i j = Descent.Frame.trans (b 1) (b 0) i j) :
    Nonempty (A ≅ B) := by
  let c : Framing A := ⟨Fin 2,U,hc,a⟩
  let d : Framing B := ⟨Fin 2,U,hc,b⟩
  have h (i j : Fin 2) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) :
      Descent.Frame.trans (a i) (a j) hi hj = Descent.Frame.trans (b i) (b j) hi hj := by
    fin_cases i <;> fin_cases j
    · rw [self,self]
    · exact congrArg Inv.inv (he W hj hi)
    · exact he W hi hj
    · rw [self,self]
  apply (c.remark_3_104_iso_iff d).mpr
  refine congrArg (leg (units X).obj 1 hc) (cl_eq_mk c.a d.a _ _ ?_)
  funext t
  exact congrArg Additive.ofMul (h (t 0) (t 1) (meet U t) (fun _ hx ↦ hx 0) (fun _ hx ↦ hx 1))

end PointOnLine

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
