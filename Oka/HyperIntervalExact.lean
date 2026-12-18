module

public import Oka.HyperIntervalMap

/-! Cutting a cochain window in two gives a short exact sequence, split in every degree. -/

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
variable (l : a ≤ b) (r : b ≤ c)

theorem cross_zero : move K l r = 0 := by
  ext n
  change into K a b n ≫ onto K b c n = 0
  by_cases h : active a b n
  · exact (off_zero K (a := b) (b := c) (i := n) (fun e => h.2.not_ge e.1)).eq_of_tgt _ _
  · exact (off_zero K h).eq_of_src _ _

def cut : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (move K (a := a) le_rfl r) (move K l (b := c) le_rfl)
    (by rw [move_comp,cross_zero])

theorem retract_term (h : active a b i → active c d i) :
    (into K a b i ≫ onto K c d i) ≫ (into K c d i ≫ onto K a b i) = 𝟙 _ := by
  by_cases v : active a b i
  · rw [assoc,onto_into_assoc K (h v),into_onto]
  · exact (off_zero K v).eq_of_src _ _

def split (n : ℤ) : ((cut K l r).map (eval C (.up ℤ) n)).Splitting where
  r := into K a c n ≫ onto K a b n
  s := into K b c n ≫ onto K a c n
  f_r := retract_term K (fun v => ⟨v.1,v.2.trans_le r⟩)
  s_g := retract_term K (fun v => ⟨l.trans v.1,v.2⟩)
  id := by
    change (into K a c n ≫ onto K a b n) ≫ (into K a b n ≫ onto K a c n) +
      (into K a c n ≫ onto K b c n) ≫ (into K b c n ≫ onto K a c n) = 𝟙 _
    rcases lt_or_ge ((-n : ℤ) : EInt) b with v|v
    · have z : IsZero (term K b c n) := off_zero K (fun e => v.not_ge e.1)
      rw [z.eq_of_src (into K b c n) 0,zero_comp,comp_zero,add_zero]
      exact retract_term K (fun e => ⟨e.1,v⟩)
    · have z : IsZero (term K a b n) := off_zero K (fun e => e.2.not_ge v)
      rw [z.eq_of_src (into K a b n) 0,zero_comp,comp_zero,zero_add]
      exact retract_term K (fun e => ⟨v,e.2⟩)

theorem cut_exact : (cut K l r).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => (split K l r n).shortExact
end Oka.Grauert.Hyper.Terms
