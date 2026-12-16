module

public import ANNS.ChapterII.IntrinsicExtension

/-! # ANNS II.3.74. Mayer–Vietoris with both local terms computed on the subspaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

def diagonal (U V : Opens X) (q : ℕ) :
    (localGroups R (U ⊓ V) q).obj F ⟶
      (localGroups R U q).obj F ⊞ (localGroups R V q).obj F :=
  biprod.lift (extend R F inf_le_left q) (extend R F inf_le_right q)

def subtract (U V : Opens X) (q : ℕ) :
    (localGroups R U q).obj F ⊞ (localGroups R V q).obj F ⟶ (whole R q).obj F :=
  biprod.desc (toAmbient R F U q) (-(toAmbient R F V q))

def pairIso (U V : Opens X) (q : ℕ) :=
  biprod.mapIso ((comparison R U q).app F).symm ((comparison R V q).app F).symm

theorem diagonal_eq (U V : Opens X) (q : ℕ) :
    diagonal R F U V q ≫ (pairIso R F U V q).hom =
      (comparison R (U ⊓ V) q).inv.app F ≫ left R F U V q := by
  apply biprod.hom_ext <;> simp [pairIso,diagonal,left,extend]

theorem subtract_eq (U V : Opens X) (q : ℕ) :
    subtract R F U V q ≫ (wholeIso R q).inv.app F =
      (pairIso R F U V q).hom ≫ right R F U V q := by
  apply biprod.hom_ext' <;> simp [pairIso,subtract,right,toAmbient]

variable [LocallyCompactSpace X]

def connecting (h : U ⊔ V = ⊤) (q : ℕ) :
    (whole R q).obj F ⟶ (localGroups R (U ⊓ V) (q+1)).obj F :=
  (wholeIso R q).inv.app F ≫ boundary R F h q ≫ (comparison R (U ⊓ V) (q+1)).hom.app F

theorem connecting_eq (h : U ⊔ V = ⊤) (q : ℕ) :
    connecting R F h q ≫ (comparison R (U ⊓ V) (q+1)).inv.app F =
      (wholeIso R q).inv.app F ≫ boundary R F h q := by
  simp [connecting]

/-- With the intrinsic definition of Hc(W, F|W). This is the +,+ / +,−
convention of ANNS, as in the original sequence on the ambient space. -/
theorem proposition_3_74 (h : U ⊔ V = ⊤) :
    Mono (diagonal R F U V 0) ∧ ∀ q : ℕ,
      ExactPair (diagonal R F U V q) (subtract R F U V q) ∧
      ExactPair (subtract R F U V q) (connecting R F h q) ∧
      ExactPair (connecting R F h q) (diagonal R F U V (q+1)) := by
  obtain ⟨hm,he⟩ := CompactMV.proposition_3_74 R F h
  constructor
  · have hi : Mono (diagonal R F U V 0 ≫ (pairIso R F U V 0).hom) := by
      rw [diagonal_eq]
      infer_instance
    exact mono_of_mono _ (pairIso R F U V 0).hom
  intro q
  obtain ⟨hx,hy,hz⟩ := he q
  let i := fun q ↦ ((comparison R (U ⊓ V) q).app F).symm
  let j := ((wholeIso R q).app F).symm
  exact ⟨hx.transport (i q) (pairIso R F U V q) j (diagonal_eq R F U V q)
      (subtract_eq R F U V q),
    hy.transport (pairIso R F U V q) j (i (q+1)) (subtract_eq R F U V q)
      (connecting_eq R F h q),
    hz.transport j (i (q+1)) (pairIso R F U V (q+1)) (connecting_eq R F h q)
      (diagonal_eq R F U V (q+1))⟩

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
