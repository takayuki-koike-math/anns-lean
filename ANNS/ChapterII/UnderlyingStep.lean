module

public import ANNS.ChapterII.UnderlyingDescent

/-! # ANNS II.3.66. Canonical degree shift and compatibility with maps of short exact sequences. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Underlying

universe u

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext enough
variable {X : TopCat.{u}} {F G : AbSheaf X} {n : ℕ}

open SheafModules
attribute [local instance] ANNS.ChapterII.sections_additive
variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {S T : ShortComplex (SheafOfModules.{u} R)}


namespace Level

variable (e : Level R n)

def value (h : S.ShortExact) [Injective S.X₂] (z : (D R (n+1)).obj S.X₁) : H S.X₁ (n+1) :=
  δ' h n (e.equiv S.X₃ ((onto h n z).choose))

theorem value_δ (h : S.ShortExact) [Injective S.X₂] (x : (D R n).obj S.X₃) :
    e.value h (δ h n x) = δ' h n (e.equiv S.X₃ x) := by
  apply sub_eq_zero.mp
  unfold value
  rw [← map_sub,← map_sub,e.vanish h,map_sub,(onto h n _).choose_spec,sub_self]

def hom (h : S.ShortExact) [Injective S.X₂] : (D R (n+1)).obj S.X₁ →+ H S.X₁ (n+1) where
  toFun := e.value h
  map_zero' := by
    rw [← map_zero (δ h n).hom,value_δ,map_zero,map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := onto h n a
    obtain ⟨y,rfl⟩ := onto h n b
    rw [← map_add (δ h n).hom x y,value_δ,value_δ,value_δ,map_add,map_add]

theorem bijective (h : S.ShortExact) [Injective S.X₂] : Function.Bijective (e.hom h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := onto h n z
    change e.value h (δ h n x) = 0 at hz
    rwa [value_δ,e.vanish h] at hz
  · intro z
    obtain ⟨x,rfl⟩ := onto' h n z
    obtain ⟨x,rfl⟩ := (e.equiv S.X₃).surjective x
    exact ⟨δ h n x,e.value_δ h x⟩

def shift (h : S.ShortExact) [Injective S.X₂] :
    (D R (n+1)).obj S.X₁ ≃+ H S.X₁ (n+1) :=
  AddEquiv.ofBijective (e.hom h) (e.bijective h)

theorem shift_δ (h : S.ShortExact) [Injective S.X₂] (x : (D R n).obj S.X₃) :
    e.shift h (δ h n x) = δ' h n (e.equiv S.X₃ x) := e.value_δ h x

theorem δ_natural (h : S.ShortExact) (k : T.ShortExact) (f : S ⟶ T)
    (x : (D R n).obj S.X₃) :
    (D R (n+1)).map f.τ₁ (δ h n x) = δ k n ((D R n).map f.τ₃ x) :=
  ConcreteCategory.congr_hom (proposition_3_47_iii_naturality _ h k f n) x

theorem δ'_natural (h : S.ShortExact) (k : T.ShortExact) (f : S ⟶ T) (x : H S.X₃ n) :
    Sheaf.H.map ((forgetAb R).map f.τ₁) (n+1) (δ' h n x) =
      δ' k n (Sheaf.H.map ((forgetAb R).map f.τ₃) n x) :=
  (Sheaf.H.δ_naturality n (n+1) rfl (forgetExact h) (forgetExact k)
    ((forgetAb R).mapShortComplex.map f) x).symm

theorem shift_natural (h : S.ShortExact) (k : T.ShortExact) [Injective S.X₂] [Injective T.X₂]
    (f : S ⟶ T) (z : (D R (n+1)).obj S.X₁) :
    e.shift k ((D R (n+1)).map f.τ₁ z) =
      Sheaf.H.map ((forgetAb R).map f.τ₁) (n+1) (e.shift h z) := by
  obtain ⟨x,rfl⟩ := onto h n z
  rw [δ_natural h k f,shift_δ,shift_δ,δ'_natural h k f,e.natural]

end Level

end ANNS.ChapterII.Underlying
