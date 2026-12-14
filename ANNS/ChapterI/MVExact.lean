module

public import ANNS.ChapterI.MVGlue

/-! # Mayer–Vietoris for two simplicial subcomplexes with arbitrary abelian coefficients
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical
universe u v w

namespace ANNS.MayerVietoris

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
  {X : SSet.{u}} (R : C) (A B : X.Subcomplex)

theorem sub_mono : Mono (SSet.chainComplexMap A.ι R) where
  right_cancellation := by
    intro D f g h
    ext n : 1
    have he := congrArg (fun k : D ⟶ X.chainComplex R ↦
      k.f n ≫ SubcomplexChains.degreeRetraction A R n) h
    simpa only [comp_f,Category.assoc,SubcomplexChains.inclusion_retraction,Category.comp_id] using he

variable {A B} in
theorem incl_mono (h : A ≤ B) : Mono (incl R h) := by
  have := sub_mono R A
  apply mono_of_mono_fac (f := SSet.chainComplexMap B.ι R) (h := SSet.chainComplexMap A.ι R)
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro s
  rw [comp_f,← Category.assoc,inj_incl,SSet.ι_chainComplexMap_f,SSet.ι_chainComplexMap_f]
  rfl

abbrev sequence := (union_pushout R A B).shortComplex

theorem shortExact : (sequence R A B).ShortExact where
  exact := (union_pushout R A B).exact_shortComplex
  mono_f := by
    have := incl_mono R (inf_le_left : A ⊓ B ≤ A)
    apply mono_of_mono_fac (f := biprod.fst) (h := fstIn R A B)
    exact biprod.lift_fst _ _
  epi_g := (union_pushout R A B).epi_shortComplex_g

/-- The connecting morphism in the Mayer–Vietoris sequence. -/
def connect (n : ℕ) :
    (chains R (A ⊔ B)).homology (n+1) ⟶ (chains R (A ⊓ B)).homology n :=
  (shortExact R A B).δ _ _ rfl

theorem middle_zero (n : ℕ)
    (ha : IsZero ((chains R A).homology n)) (hb : IsZero ((chains R B).homology n)) :
    IsZero ((sequence R A B).X₂.homology n) := by
  change IsZero ((chains R A ⊞ chains R B).homology n)
  rw [IsZero.iff_id_eq_zero,← homologyMap_id,← biprod.total,homologyMap_add,
    homologyMap_comp,homologyMap_comp,ha.eq_of_tgt (homologyMap _ _) 0,
    hb.eq_of_tgt (homologyMap _ _) 0,zero_comp,zero_comp,zero_add]

def connectIso (n : ℕ)
    (ha : ∀ i, n ≤ i → IsZero ((chains R A).homology i))
    (hb : ∀ i, n ≤ i → IsZero ((chains R B).homology i)) :
    (chains R (A ⊔ B)).homology (n+1) ≅ (chains R (A ⊓ B)).homology n :=
  (shortExact R A B).δIso _ _ rfl
    (middle_zero R A B _ (ha _ (Nat.le_succ _)) (hb _ (Nat.le_succ _)))
    (middle_zero R A B _ (ha _ le_rfl) (hb _ le_rfl))

end ANNS.MayerVietoris
