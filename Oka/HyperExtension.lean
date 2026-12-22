module

public import Oka.DerivedSequence
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-! Compatibility of an additive functor with extension by zero of a nonnegative cochain complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]

open ComplexShape

variable (K : CochainComplex C ℕ)

def extendComponent (n : ℤ) :
    F.obj ((K.extend embeddingUpNat).X n) ≅
      ((((F.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat).X n) :=
  if h : 0 ≤ n then
    F.mapIso (K.extendXIso embeddingUpNat (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫
      (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat
        (i := n.toNat) (Int.toNat_of_nonneg h)).symm
  else
    (F.map_isZero (CochainComplex.isZero_of_isStrictlyGE _ 0 n (lt_of_not_ge h))).iso
      (CochainComplex.isZero_of_isStrictlyGE _ 0 n (lt_of_not_ge h))

theorem extendComponent_nat (n : ℕ) :
    extendComponent F K n =
      F.mapIso (K.extendXIso embeddingUpNat (i := n) rfl) ≪≫
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat (i := n) rfl).symm := by
  simp only [extendComponent,Int.natCast_nonneg,dite_eq_left,Int.toNat_natCast]

theorem extend_naturality (i j : ℤ) :
    (extendComponent F K i).hom ≫ (((F.mapHomologicalComplex (.up ℕ)).obj K).extend
      embeddingUpNat).d i j =
    F.map ((K.extend embeddingUpNat).d i j) ≫ (extendComponent F K j).hom := by
  by_cases a : 0 ≤ i
  · by_cases b : 0 ≤ j
    · obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le a
      obtain ⟨s,rfl⟩ := Int.eq_ofNat_of_zero_le b
      rw [extendComponent_nat,extendComponent_nat,
        extend_d_eq _ embeddingUpNat (i' := (r : ℤ)) (j' := (s : ℤ)) (i := r) (j := s) rfl rfl,extend_d_eq K embeddingUpNat (i' := (r : ℤ)) (j' := (s : ℤ)) (i := r) (j := s) rfl rfl]
      simp
    · exact (CochainComplex.isZero_of_isStrictlyGE _ 0 j (lt_of_not_ge b)).eq_of_tgt _ _
  · exact (F.map_isZero (CochainComplex.isZero_of_isStrictlyGE _ 0 i (lt_of_not_ge a))).eq_of_src _ _

def mapExtendIso :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.extend embeddingUpNat) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (extendComponent F K) fun i j _ => extend_naturality F K i j

def homologyExtendIso (q : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (K.extend embeddingUpNat)).homology q ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).homology q :=
  homologyMapIso (mapExtendIso F K) q ≪≫
    ((F.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso embeddingUpNat (j := q) rfl
end Oka.Grauert.Hyper
