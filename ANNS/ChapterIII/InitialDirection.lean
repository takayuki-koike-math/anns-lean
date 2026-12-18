module

public import ANNS.ChapterIII.PointMultiplicity

/-! # ANNS III.2.61. A common line realizing the order of two nonzero germs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open scoped Weierstrass

theorem maximal_power {k : ℕ} :
    (k : ℕ∞) ≤ pointOrder a ↔ a ∈ maximal E ^ k := by
  rw [le_pointOrder,Weierstrass.maximal_eq_ker];rfl

theorem next_iff {k : ℕ} {t : ℕ∞} :
    ((k+1 : ℕ) : ℕ∞) ≤ t ↔ (k : ℕ∞) < t := by
  induction t using ENat.recTopCoe with
  | top => simp
  | coe t => rw [Nat.cast_le,Nat.cast_lt,Nat.succ_le_iff]

theorem initial_nonzero [FiniteDimensional ℂ E] (h : pointOrder a = k) :
    ∃ (f : E → ℂ) (hf : AnalyticAt ℂ f 0), ofFun f hf ≠ 0 ∧
      ∀ v : E, f v ≠ 0 → radial a v = k := by
  obtain ⟨f,hf,hhom,he⟩ := initial_power (maximal_power.mp h.ge)
  refine ⟨f,hf,?_,?_⟩
  · intro hz
    rw [hz,sub_zero] at he
    exact (lt_irrefl _ ((next_iff.mp (maximal_power.mpr he)).trans_eq h))
  intro v hv
  refine le_antisymm (le_of_not_gt ?_) (h ▸ pointOrder_le_radial a v)
  intro hlt
  have hl := (le_min (next_iff.mpr hlt) (radial_le he v)).trans (radial_sub a _ v)
  rw [sub_sub_cancel,radial_homogeneous hf hhom hv] at hl
  exact lt_irrefl _ (next_iff.mp hl)

theorem common_line [FiniteDimensional ℂ E] (ha : pointOrder a = k) (hb : pointOrder b = m) :
    ∃ v : E, radial a v = k ∧ radial b v = m := by
  obtain ⟨f,hf,hn,he⟩ := initial_nonzero ha
  obtain ⟨g,hg,ho,hd⟩ := initial_nonzero hb
  by_contra h
  apply mul_ne_zero hn ho
  apply Subtype.ext
  change ((f * g : E → ℂ) : Germ (𝓝 (0 : E)) ℂ) = ((0 : E → ℂ) : Germ (𝓝 (0 : E)) ℂ)
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun v ↦ ?_
  change f v * g v = 0
  by_contra hnz
  exact h ⟨v,he v (left_ne_zero_of_mul hnz),hd v (right_ne_zero_of_mul hnz)⟩

end ANNS.ChapterIII.VanishingOrder
