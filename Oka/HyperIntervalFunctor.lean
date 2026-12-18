module

public import Oka.HyperIntervalNatural
public import Oka.HyperIntervalSingle

/-! A chain map acts on the interval complexes, their short exact sequences and the singleton identifications. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 157000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L M : CochainComplex C ℤ}
variable {a b c d e f : EInt} {i j k : ℤ}
variable (u : K ⟶ L)

def bandMap (a b : EInt) : interval K a b ⟶ interval L a b where
  f i := into K a b i ≫ u.f i ≫ onto L a b i
  comm' i j _ := by
    by_cases v : active a b i
    · by_cases w : active a b j
      · change (_ ≫ _ ≫ _) ≫ diff L a b i j = diff K a b i j ≫ _
        simp only [diff,assoc,onto_into_assoc L v,u.comm_assoc]
        erw [assoc,assoc,onto_into_assoc K w]
        rfl
      · exact (off_zero L w).eq_of_tgt _ _
    · exact (off_zero K v).eq_of_src _ _

@[reassoc]
theorem bandMap_move (l : a ≤ c) (r : b ≤ d) :
    bandMap u a b ≫ move L l r = move K l r ≫ bandMap u c d := by
  ext i
  change (into K a b i ≫ u.f i ≫ onto L a b i) ≫ (into L a b i ≫ onto L c d i) =
    (into K a b i ≫ onto K c d i) ≫ (into K c d i ≫ u.f i ≫ onto L c d i)
  by_cases v : active a b i
  · by_cases w : active c d i
    · simp only [assoc,onto_into_assoc L v,onto_into_assoc K w]
    · exact (off_zero L w).eq_of_tgt _ _
  · exact (off_zero K v).eq_of_src _ _

def splitMap (l : a ≤ b) (r : b ≤ c) : cut K l r ⟶ cut L l r where
  τ₁ := bandMap u a b
  τ₂ := bandMap u a c
  τ₃ := bandMap u b c
  comm₁₂ := bandMap_move u (a := a) le_rfl r
  comm₂₃ := bandMap_move u l (b := c) le_rfl

theorem one_natural (h : singletonBand a b i) :
    bandMap u a b ≫ (oneIso L h).hom =
      (oneIso K h).hom ≫ (single C (.up ℤ) i).map (u.f i) := by
  apply to_single_hom_ext
  simp only [comp_f,oneIso_f,single_map_f_self]
  change (into K a b i ≫ u.f i ≫ onto L a b i) ≫ _ = _
  rw [assoc,assoc,onto_into_assoc L ((h i).mpr rfl)]
  erw [assoc,Iso.inv_hom_id_assoc]
  rfl
end Oka.Grauert.Hyper.Terms
