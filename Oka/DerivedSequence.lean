module

public import Oka.HorseshoeResolution

/-! Long exact sequences for the actual right derived functors of any additive functor between abelian categories. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}
variable {D : Type*} [Category* D] [Abelian D]
variable [HasInjectiveResolutions C]


open HomologicalComplex

structure ExactPair {P Q R : D} (a : P ⟶ Q) (b : Q ⟶ R) : Prop where
  zero : a ≫ b = 0
  exact : (ShortComplex.mk a b zero).Exact

theorem exact_pair_of_iso {P Q R : D} {a : P ⟶ Q} {b : Q ⟶ R}
    {L : ShortComplex D} (h : L.Exact)
    (x : P ≅ L.X₁) (y : Q ≅ L.X₂) (z : R ≅ L.X₃)
    (he : a ≫ y.hom = x.hom ≫ L.f) (hf : b ≫ z.hom = y.hom ≫ L.g) : ExactPair a b := by
  have hz : a ≫ b = 0 := by
    rw [← cancel_mono z.hom,assoc,hf,← assoc,he,assoc,L.zero,comp_zero,zero_comp]
  exact ⟨hz,(ShortComplex.exact_iff_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk a b hz) (S₂ := L) x y z he.symm hf.symm)).mpr h⟩

structure LongExact (F : C ⥤ D) [F.Additive] (S : ShortComplex C) where
  connecting (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n+1)).obj S.X₁
  first (n : ℕ) : ExactPair (connecting n) ((F.rightDerived (n+1)).map S.f)
  middle (n : ℕ) : ExactPair ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g)
  last (n : ℕ) : ExactPair ((F.rightDerived n).map S.g) (connecting n)

variable (F : C ⥤ D) [F.Additive] (h : S.ShortExact)
variable {I : InjectiveResolution S.X₁} {J : InjectiveResolution S.X₃}
variable (T : Twist S I J)

theorem left_natural (n : ℕ) :
    (F.rightDerived n).map S.f ≫ ((resolution T h).isoRightDerivedObj F n).hom =
      (I.isoRightDerivedObj F n).hom ≫
        homologyMap ((F.mapHomologicalComplex _).map (left T)) n :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality _ _ _ _ (by
    rw [resolution_aug]; exact (left_aug T).symm) _ _

theorem right_natural (n : ℕ) :
    (F.rightDerived n).map S.g ≫ (J.isoRightDerivedObj F n).hom =
      ((resolution T h).isoRightDerivedObj F n).hom ≫
        homologyMap ((F.mapHomologicalComplex _).map (right T)) n :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality _ _ _ _ (by
    rw [resolution_aug]; exact right_aug T) _ _

def connecting (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n+1)).obj S.X₁ :=
  (J.isoRightDerivedObj F n).hom ≫
    (map_exact T F).δ n (n+1) rfl ≫ (I.isoRightDerivedObj F (n+1)).inv

theorem connecting_comp (n : ℕ) :
    connecting F T n ≫ (I.isoRightDerivedObj F (n+1)).hom =
      (J.isoRightDerivedObj F n).hom ≫ (map_exact T F).δ n (n+1) rfl := by
  simp [connecting]

def sequence : LongExact F S where
  connecting := connecting F T
  first n := exact_pair_of_iso ((map_exact T F).homology_exact₁ n (n+1) rfl)
    (J.isoRightDerivedObj _ _) (I.isoRightDerivedObj _ _) ((resolution T h).isoRightDerivedObj _ _)
    (connecting_comp F T n) (left_natural F h T _)
  middle n := exact_pair_of_iso ((map_exact T F).homology_exact₂ n)
    (I.isoRightDerivedObj _ _) ((resolution T h).isoRightDerivedObj _ _) (J.isoRightDerivedObj _ _)
    (left_natural F h T n) (right_natural F h T n)
  last n := exact_pair_of_iso ((map_exact T F).homology_exact₃ n (n+1) rfl)
    ((resolution T h).isoRightDerivedObj _ _) (J.isoRightDerivedObj _ _) (I.isoRightDerivedObj _ _)
    (right_natural F h T n) (connecting_comp F T n)

def longExact (h : S.ShortExact) : LongExact F S :=
  sequence F h (Classical.choice (twist h (injectiveResolution _) (injectiveResolution _)))

end Oka.Grauert.Horseshoe
