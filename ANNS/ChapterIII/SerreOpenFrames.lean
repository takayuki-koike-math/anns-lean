module

public import ANNS.ChapterII.OpenRankChart
public import ANNS.ChapterII.RankDescentRecovery
public import ANNS.ChapterII.RankDescentTranspose

/-! # ANNS III.2.121. Transition matrices of restricted frames in the original coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen

open ANNS.ChapterII ANNS.ChapterII.Ringed
open SheafModules.CompactMV.Intrinsic (onRing)
open Modules Descent Descent.Frame OpenRank
open InternalHom (sections atOpen homSheaf)
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X}
variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

open RankDescent
variable {V : Opens X} {r : ℕ}

theorem chart_change (e : Triv M U r) (f : Triv M V r)
    (h : P ≤ inside W U) (k : P ≤ inside W V) (i j : Fin r) :
    ((chart a e).change (chart a f) h k).val i j =
      translate a P ((e.change f (out_le h) (out_le k)).val i j) := by
  rw [Triv.change_eq, Triv.change_eq, Triv.matrix_basis, Triv.matrix_basis]
  change translate a P (e.coord (out_le h) ((f.coord (out_le k)).symm
    ((translate a P).symm ∘ Pi.single j 1)) i) = _
  have he : ((translate a P).symm ∘ Pi.single j 1) =
      (Pi.single j 1 : Fin r → R X (out P)) := by
    funext l
    by_cases hl : l = j <;> simp [hl]
  rw [he]
  rfl

def align (b : Frames N r) (e : ∀ i, Triv M (b.U i) r)
    (h : ∀ (i j : b.I) {T : Opens X} (u : T ≤ b.U i) (v : T ≤ b.U j),
      (e i).change (e j) u v = (b.e i).change (b.e j) u v) : M ≅ N := by
  let d : Frames M r := ⟨b.I,b.U,b.cover,e⟩
  have he : d.transition = b.transition := by
    have ht : d.transition.matrix = b.transition.matrix := by
      funext i j
      exact h i j inf_le_left inf_le_right
    dsimp only [d,Frames.transition] at ht ⊢
    congr
  exact d.recovery ≪≫ eqToIso (congrArg Cocycle.moduleSheaf he) ≪≫ b.recovery.symm

end ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen
