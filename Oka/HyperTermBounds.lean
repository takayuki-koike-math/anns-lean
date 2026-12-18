module

public import Oka.HyperTermPage

/-! The full interval recovers the complex. Lower and upper tails give the two independent bounds for convergence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 146000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable (K : CochainComplex.Plus C)
variable {a b c d e f : EInt} {i j k : ℤ}
open DerivedCategory

omit [HasDerivedCategory.{w} C] in
theorem full_active (n : ℤ) : active ⊥ ⊤ n := ⟨bot_le,lt_of_lt_of_le (show ((-n : ℤ) : EInt) < ((-n+1 : ℤ) : EInt) by simp) le_top⟩

omit [HasDerivedCategory.{w} C] in
def whole : interval K.obj ⊥ ⊤ ≅ K.obj :=
  Hom.isoOfComponents (fun n => termIso K.obj (full_active n)) (by
    intro i j _
    change into K.obj ⊥ ⊤ i ≫ K.obj.d i j =
      (into K.obj ⊥ ⊤ i ≫ K.obj.d i j ≫ onto K.obj ⊥ ⊤ j) ≫ into K.obj ⊥ ⊤ j
    rw [assoc,assoc,onto_into K.obj (full_active j),comp_id])

def wholeIso : piece K ⊥ ⊤ ≅ Plus.Q.obj K :=
  Plus.ι.preimageIso (Q.mapIso (whole K))

theorem piece_ge (m : ℤ) :
    (piece K ⊥ (m : EInt)).IsGE (-m+1) := by
  have : (interval K.obj ⊥ m).IsStrictlyGE (-m+1) := by
    apply (CochainComplex.isStrictlyGE_iff _ _).mpr
    intro i e
    apply off_zero
    intro v
    have g : -i < m := by simpa using v.2
    omega
  exact (Plus.isGE_ι_obj_iff _ _).mp
    (inferInstanceAs ((Q.obj (interval K.obj ⊥ m)).IsGE (-m+1)))

theorem piece_zero (l : ℤ) [K.obj.IsStrictlyGE l] (m : ℤ) (h : -m < l) :
    IsZero (piece K (m : EInt) ⊤) := by
  have z : IsZero (interval K.obj (m : EInt) ⊤) := by
    rw [IsZero.iff_id_eq_zero]
    ext i
    by_cases t : active m ⊤ i
    · have g : m ≤ -i := by simpa using t.1
      have u := (CochainComplex.isStrictlyGE_iff K.obj l).mp
        inferInstance i (by omega)
      exact (u.of_iso (termIso K.obj t)).eq_of_src _ _
    · exact (off_zero K.obj t).eq_of_src _ _
  rw [IsZero.iff_id_eq_zero]
  apply Plus.ι.map_injective
  rw [Plus.ι.map_id,Plus.ι.map_zero]
  exact (Q.map_isZero z).eq_of_src _ _
end Oka.Grauert.Hyper.Terms
