module

public import ANNS.ChapterI.IntegralSimplicialFunctionCochains

/-! # ANNS III.2, (202)–(203). Contiguous faces in the simplex category -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Function
open scoped Simplicial BigOperators Classical
namespace ANNS.ChapterIII.IntersectionCup

open ANNS.Integral.SimplicialCochains

variable {n m p q r : ℕ}

open SimplexCategory

def interval (r : ℕ) (h : r + m ≤ n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨r+i.val,by omega⟩,fun i j e => Nat.add_le_add_left e _⟩

theorem skip (i : Fin (n+1)) (j : Fin n) :
    (i.succAbove j).val = if i.val ≤ j.val then j.val+1 else j.val := by
  split_ifs with h
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    rfl
  rw [Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_of_not_le h)]
  rfl

theorem before (h : r + m ≤ n) (i : Fin (n+2)) (t : i.val ≤ r) :
    interval r h ≫ δ i = interval (r+1) (m:=m) (n:=n+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext z
  change Fin (m+1) at z
  apply Fin.ext
  change (i.succAbove ⟨r + z.val,by omega⟩).val = r+1+z.val
  rw [skip]
  simp only
  split <;> omega

theorem after (h : r + m ≤ n) (i : Fin (n+2)) (t : r+m < i.val) :
    interval r h ≫ δ i = interval r (m:=m) (n:=n+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext z
  change Fin (m+1) at z
  apply Fin.ext
  change (i.succAbove ⟨r + z.val,by omega⟩).val = r+z.val
  rw [skip]
  simp only
  split <;> omega

theorem inside (h : r + m ≤ n) (i : Fin (n+2)) (j : Fin (m+2)) (t : i.val = r+j.val) :
    interval r h ≫ δ i = δ j ≫ interval r (m:=m+1) (n:=n+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext z
  change Fin (m+1) at z
  apply Fin.ext
  change (i.succAbove ⟨r + z.val,by omega⟩).val = r + (j.succAbove z).val
  rw [skip,skip]
  simp only
  split_ifs <;> omega

end ANNS.ChapterIII.IntersectionCup
