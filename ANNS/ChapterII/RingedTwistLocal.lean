module

public import ANNS.ChapterII.RingedTwist

/-! # II.3.105. Tensoring by a line preserves local bijectivity before sheafification -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

abbrev J (X : RingedSpace.{u}) := Opens.grothendieckTopology X.carrier
abbrev Local (f : A ⟶ B) := (J X).W ((PresheafOfModules.toPresheaf (ring X).obj).map f)

theorem rest_rest (h : D ≤ T) (k : T ≤ U) (x : ev A U) :
    rest h (rest k x) = rest (h.trans k) x :=
  (A.map_comp_apply (homOfLE k).op (homOfLE h).op x).symm

theorem natural (f : A ⟶ B) (h : D ≤ T) (x : ev A T) :
    f.app (op D) (rest h x) = rest h (f.app (op T) x) :=
  PresheafOfModules.naturality_apply f (homOfLE h).op x

theorem local_inj (f : A ⟶ B) (hf : Local f) (x y : ev A T)
    (h : f.app (op T) x = f.app (op T) y) (p : X) (hp : p ∈ T) :
    ∃ (D : Opens X) (k : D ≤ T), rest k x = rest k y ∧ p ∈ D := by
  obtain ⟨D,i,e,hp⟩ := hf.isLocallyInjective.equalizerSieve_mem x y h p hp
  exact ⟨D,i.le,e,hp⟩

theorem local_surj (f : A ⟶ B) (hf : Local f) (x : ev B T) (p : X) (hp : p ∈ T) :
    ∃ (D : Opens X) (k : D ≤ T) (y : ev A D), f.app (op D) y = rest k x ∧ p ∈ D := by
  obtain ⟨D,i,⟨y,e⟩,hp⟩ := hf.isLocallySurjective.imageSieve_mem x p hp
  exact ⟨D,i.le,y,e,hp⟩

theorem whisker_local (c : Framing M) (f : A ⟶ B) (hf : Local f) :
    Local (X := X) (f ▷ base M) := by
  apply (GrothendieckTopology.W_iff_isLocallyBijective _ _).mpr
  constructor
  · constructor
    intro V x y e p h
    change ev (prod A M) V.unop at x y
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show p ∈ iSup c.family by rw [c.total]; trivial)
    let T := V.unop ⊓ c.family i
    let k : T ≤ V.unop := inf_le_left
    let l : T ≤ c.family i := inf_le_right
    let a := coord A (c.frame i) l
    have hu : (f ▷ base M).app (op T) (rest k x) = (f ▷ base M).app (op T) (rest k y) :=
      (natural (A := prod A M) (B := prod B M) (f ▷ base M) k x).trans
        ((congrArg (rest (A := prod B M) k) e).trans
          (natural (A := prod A M) (B := prod B M) (f ▷ base M) k y).symm)
    have he : f.app (op T) (a (rest k x)) = f.app (op T) (a (rest k y)) :=
      (coord_map f (c.frame i) l _).symm.trans
        ((congrArg (coord B (c.frame i) l) hu).trans (coord_map f (c.frame i) l _))
    obtain ⟨D,d,hd,hm⟩ := local_inj f hf _ _ he p ⟨h,hi⟩
    refine ⟨D,homOfLE (d.trans k),?_,hm⟩
    apply (coord A (c.frame i) (d.trans l)).injective
    change coord A _ _ (rest (d.trans k) x) = coord A _ _ (rest (d.trans k) y)
    rw [←rest_rest d k x,←rest_rest d k y,coord_res _ l d,coord_res _ l d]
    exact hd
  · constructor
    intro V x p h
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show p ∈ iSup c.family by rw [c.total]; trivial)
    let T := V ⊓ c.family i
    let k : T ≤ V := inf_le_left
    let l : T ≤ c.family i := inf_le_right
    obtain ⟨D,d,y,hd,hm⟩ :=
      local_surj f hf (coord B (c.frame i) l (rest k x)) p ⟨h,hi⟩
    let z := (coord A (c.frame i) (d.trans l)).symm y
    refine ⟨D,homOfLE (d.trans k),⟨z,?_⟩,hm⟩
    apply (coord B (c.frame i) (d.trans l)).injective
    change coord B (c.frame i) (d.trans l) ((f ▷ base M).app (op D) z) =
      coord B _ _ (rest (d.trans k) x)
    unfold z
    rw [coord_map,LinearEquiv.apply_symm_apply,hd,←coord_res,rest_rest]

end Twist
end Descent
end ANNS.ChapterII.Ringed
