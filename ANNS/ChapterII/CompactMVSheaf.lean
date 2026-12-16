module

public import ANNS.ChapterII.CompactMVChainMaps

/-! # ANNS II.3.74. The natural long exact sequence with compact supports -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open HomologicalComplex
open MayerVietoris (signed signed_map signed_shortExact_of_pair resolution_flabby liftMap)

variable [T2Space X] {U V W : Opens X}

/-- ANNS uses the support-family model on the ambient space. -/
abbrev groups (U : Opens X) (n : ℕ) := LocalSequence.supportGroups R (withinOpen U) n
abbrev comparison {F : SheafOfModules.{u} R} (I : InjectiveResolution F) (U : Opens X) (n : ℕ) :=
  LocalSequence.compare R (withinOpen U) I n

variable (F : SheafOfModules.{u} R)

def extendH (i : U ≤ V) (q : ℕ) :
    (groups R U q).obj F ⟶ (groups R V q).obj F :=
  (comparison R (injectiveResolution F) U q).hom ≫
    homologyMap (extendComplex R (injectiveResolution F).cocomplex i) q ≫
      (comparison R (injectiveResolution F) V q).inv

def left (U V : Opens X) (q : ℕ) :
    (groups R (U ⊓ V) q).obj F ⟶ (groups R U q).obj F ⊞ (groups R V q).obj F :=
  biprod.lift (extendH R F inf_le_left q) (extendH R F inf_le_right q)

def right (U V : Opens X) (q : ℕ) :
    (groups R U q).obj F ⊞ (groups R V q).obj F ⟶ (groups R ⊤ q).obj F :=
  biprod.desc (extendH R F le_top q) (-(extendH R F le_top q))

def boundary [LocallyCompactSpace X] (h : U ⊔ V = ⊤) (q : ℕ) :
    (groups R ⊤ q).obj F ⟶ (groups R (U ⊓ V) (q+1)).obj F :=
  (comparison R (injectiveResolution F) ⊤ q).hom ≫
    connecting R _ h (resolution_flabby R (injectiveResolution F)) q ≫
      (comparison R (injectiveResolution F) (U ⊓ V) (q+1)).inv

def comparePair (U V : Opens X) (q : ℕ) :=
  biprod.mapIso (comparison R (injectiveResolution F) U q)
    (comparison R (injectiveResolution F) V q)

theorem compareLeft (U V : Opens X) (q : ℕ) :
    left R F U V q ≫ (comparePair R F U V q).hom =
      (comparison R (injectiveResolution F) (U ⊓ V) q).hom ≫
        pair R (injectiveResolution F).cocomplex U V q := by
  apply biprod.hom_ext <;> simp [left,pair,comparePair,extendH]

theorem compareRight (U V : Opens X) (q : ℕ) :
    right R F U V q ≫ (comparison R (injectiveResolution F) ⊤ q).hom =
      (comparePair R F U V q).hom ≫
        difference R (injectiveResolution F).cocomplex U V q := by
  apply biprod.hom_ext' <;> simp [right,difference,comparePair,extendH]

variable [LocallyCompactSpace X]

theorem compareBoundary (h : U ⊔ V = ⊤) (q : ℕ) :
    boundary R F h q ≫ (comparison R (injectiveResolution F) (U ⊓ V) (q+1)).hom =
      (comparison R (injectiveResolution F) ⊤ q).hom ≫
        connecting R _ h (resolution_flabby R (injectiveResolution F)) q := by
  simp [boundary]

theorem proposition_3_74 (h : U ⊔ V = ⊤) :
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
  exact ⟨hm.transport (comparison R I (U ⊓ V) q) (comparePair R F U V q)
      (comparison R I ⊤ q) (compareLeft R F U V q) (compareRight R F U V q),
    hr.transport (comparePair R F U V q) (comparison R I ⊤ q)
      (comparison R I (U ⊓ V) (q+1)) (compareRight R F U V q) (compareBoundary R F h q),
    hl.transport (comparison R I ⊤ q) (comparison R I (U ⊓ V) (q+1))
      (comparePair R F U V (q+1)) (compareBoundary R F h q) (compareLeft R F U V (q+1))⟩

end CompactMV

end SheafModules

end ANNS.ChapterII
