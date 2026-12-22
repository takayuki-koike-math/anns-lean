module

public import Oka.HyperIntervalComplex

/-! Maps of cochain windows are functorial in both endpoints. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex C ℤ)
variable {a b c d e f : EInt} {i j k : ℤ}

theorem map_comm (l : a ≤ c) (r : b ≤ d) (i j : ℤ) (h : (ComplexShape.up ℤ).Rel i j) :
    (into K a b i ≫ onto K c d i) ≫ diff K c d i j =
      diff K a b i j ≫ (into K a b j ≫ onto K c d j) := by
  change i+1 = j at h
  by_cases v : active a b i
  · by_cases u : active c d j
    · have w := rev_le (i := i) (j := j) (by omega)
      have p : active c d i := ⟨u.1.trans w,v.2.trans_le r⟩
      have q : active a b j := ⟨l.trans u.1,w.trans_lt v.2⟩
      simp only [diff,assoc,onto_into_assoc K p,onto_into_assoc K q]
    · exact (off_zero K u).eq_of_tgt _ _
  · exact (off_zero K v).eq_of_src _ _

def move (l : a ≤ c) (r : b ≤ d) : interval K a b ⟶ interval K c d where
  f i := into K a b i ≫ onto K c d i
  comm' i j h := map_comm K l r i j h

@[simp]
theorem move_id (a b : EInt) :
    move K (a := a) (b := b) le_rfl le_rfl = 𝟙 (interval K a b) := by
  ext i
  exact into_onto K a b i

@[reassoc]
theorem move_comp (l : a ≤ c) (r : b ≤ d) (p : c ≤ e) (q : d ≤ f) :
    move K l r ≫ move K p q = move K (l.trans p) (r.trans q) := by
  ext i
  change (into K a b i ≫ onto K c d i) ≫ (into K c d i ≫ onto K e f i) =
    into K a b i ≫ onto K e f i
  by_cases h : active a b i
  · by_cases g : active e f i
    · have u : active c d i := ⟨p.trans g.1,h.2.trans_le r⟩
      rw [assoc,onto_into_assoc K u]
    · exact (off_zero K g).eq_of_tgt _ _
  · exact (off_zero K h).eq_of_src _ _
end Oka.Grauert.Hyper.Terms
