module

public import ANNS.ChapterII.MVComparison

/-! # ANNS II.3.67. The natural Mayer–Vietoris sequence for an arbitrary module sheaf -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

open HomologicalComplex
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {U V : Opens X} (F : SheafOfModules.{u} R)

def restrictH (i : V ≤ U) (q : ℕ) :
    (groups R U q).obj F ⟶ (groups R V q).obj F :=
  (comparison R (injectiveResolution F) U q).hom ≫
    homologyMap (restrictComplex R (injectiveResolution F).cocomplex i) q ≫
      (comparison R (injectiveResolution F) V q).inv

def left (U V : Opens X) (q : ℕ) :
    (groups R ⊤ q).obj F ⟶ (groups R U q).obj F ⊞ (groups R V q).obj F :=
  biprod.lift (restrictH R F le_top q) (restrictH R F le_top q)

def right (U V : Opens X) (q : ℕ) :
    (groups R U q).obj F ⊞ (groups R V q).obj F ⟶ (groups R (U ⊓ V) q).obj F :=
  biprod.desc (restrictH R F inf_le_left q) (-(restrictH R F inf_le_right q))

def boundary (h : U ⊔ V = ⊤) (q : ℕ) :
    (groups R (U ⊓ V) q).obj F ⟶ (groups R ⊤ (q+1)).obj F :=
  (comparison R (injectiveResolution F) (U ⊓ V) q).hom ≫
    connecting R _ h (resolution_flabby R (injectiveResolution F)) q ≫
      (comparison R (injectiveResolution F) ⊤ (q+1)).inv

def comparePair (U V : Opens X) (q : ℕ) :=
  biprod.mapIso (comparison R (injectiveResolution F) U q)
    (comparison R (injectiveResolution F) V q)

theorem compareLeft (U V : Opens X) (q : ℕ) :
    left R F U V q ≫ (comparePair R F U V q).hom =
      (comparison R (injectiveResolution F) ⊤ q).hom ≫
        pair R (injectiveResolution F).cocomplex U V q := by
  apply biprod.hom_ext <;> simp [left,pair,comparePair,restrictH]

theorem compareRight (U V : Opens X) (q : ℕ) :
    right R F U V q ≫ (comparison R (injectiveResolution F) (U ⊓ V) q).hom =
      (comparePair R F U V q).hom ≫
        difference R (injectiveResolution F).cocomplex U V q := by
  apply biprod.hom_ext' <;> simp [right,difference,comparePair,restrictH]

theorem compareBoundary (h : U ⊔ V = ⊤) (q : ℕ) :
    boundary R F h q ≫ (comparison R (injectiveResolution F) ⊤ (q+1)).hom =
      (comparison R (injectiveResolution F) (U ⊓ V) q).hom ≫
        connecting R _ h (resolution_flabby R (injectiveResolution F)) q := by
  simp [boundary]

theorem proposition_3_67 (h : U ⊔ V = ⊤) :
    Mono (left R F U V 0) ∧ ∀ q : ℕ,
      ExactPair (left R F U V q) (right R F U V q) ∧
      ExactPair (right R F U V q) (boundary R F h q) ∧
      ExactPair (boundary R F h q) (left R F U V (q+1)) := by
  let I := injectiveResolution F
  have hf := resolution_flabby R I
  constructor
  · have hm := pair_mono R _ h hf
    have hc : Mono (left R F U V 0 ≫ (comparePair R F U V 0).hom) := by
      rw [compareLeft]
      infer_instance
    exact mono_of_mono _ (comparePair R F U V 0).hom
  intro q
  obtain ⟨hm,hr,hl⟩ := exact_sequence R _ h hf q
  exact ⟨hm.transport (comparison R I ⊤ q) (comparePair R F U V q)
      (comparison R I (U ⊓ V) q) (compareLeft R F U V q) (compareRight R F U V q),
    hr.transport (comparePair R F U V q) (comparison R I (U ⊓ V) q)
      (comparison R I ⊤ (q+1)) (compareRight R F U V q) (compareBoundary R F h q),
    hl.transport (comparison R I (U ⊓ V) q) (comparison R I ⊤ (q+1))
      (comparePair R F U V (q+1)) (compareBoundary R F h q) (compareLeft R F U V (q+1))⟩

end MayerVietoris

end ANNS.ChapterII
