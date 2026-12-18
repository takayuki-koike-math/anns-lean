module

public import ANNS.ChapterIII.CoordinateMaximal

/-! # ANNS III.2.61. Computing a homogeneous representative of each layer of the maximal ideal -/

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

/-- A representative for a class modulo m^(k+1). -/
def Initial (k : ℕ) (a : HolGerm E) : Prop :=
  ∃ (f : E → ℂ) (hf : AnalyticAt ℂ f 0),
    (∀ (t : ℂ) (v : E), f (t • v) = t^k * f v) ∧ a - ofFun f hf ∈ maximal E ^ (k+1)

theorem Initial.zero (k : ℕ) : Initial k (0 : HolGerm E) := by
  refine ⟨fun _ ↦ 0,analyticAt_const,by simp,?_⟩
  change (0 : HolGerm E) - 0 ∈ _
  simp

theorem Initial.add (ha : Initial k a) (hb : Initial k b) : Initial k (a + b) := by
  obtain ⟨f,hf,hf',e⟩ := ha
  obtain ⟨g,hg,hg',d⟩ := hb
  refine ⟨f + g,hf.add hg,fun t v ↦ by simp only [Pi.add_apply,hf',hg',mul_add],?_⟩
  change a + b - (ofFun f hf + ofFun g hg) ∈ _
  rw [add_sub_add_comm]
  exact Ideal.add_mem _ e d

theorem Initial.sum {I : Type} (F : I → HolGerm E) (s : Finset I)
    (hf : ∀ i, Initial k (F i)) : Initial k (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero k
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih

theorem Initial.mul (ha : Initial k a) (hb : Initial m b)
    (ha' : a ∈ maximal E ^ k) (hb' : b ∈ maximal E ^ m) : Initial (k+m) (a*b) := by
  obtain ⟨f,hf,hf',e⟩ := ha
  obtain ⟨g,hg,hg',d⟩ := hb
  refine ⟨f * g,hf.mul hg,fun t v ↦ ?_,?_⟩
  · simp only [Pi.mul_apply,hf',hg',pow_add,mul_mul_mul_comm]
  change a*b - ofFun f hf * ofFun g hg ∈ _
  have he : ofFun f hf ∈ maximal E ^ k := by
    have hc := Ideal.sub_mem _ ha' ((Ideal.pow_le_pow_right (Nat.le_succ k)) e)
    rwa [sub_sub_cancel] at hc
  have eq : a*b - ofFun f hf * ofFun g hg =
      (a - ofFun f hf)*b + ofFun f hf*(b - ofFun g hg) := by ring
  rw [eq]
  apply Ideal.add_mem
  · rw [add_right_comm k m 1,pow_add]
    exact Ideal.mul_mem_mul e hb'
  rw [add_assoc,pow_add]
  exact Ideal.mul_mem_mul he d

theorem initial_const (a : HolGerm E) : Initial 0 a := by
  refine ⟨fun _ ↦ value a,analyticAt_const,by simp,?_⟩
  rw [zero_add,pow_one]
  change value _ = 0
  rw [map_sub,value_ofFun,sub_self]

omit [Fintype ι] in
theorem initial_coord (e : E ≃L[ℂ] (ι → ℂ)) (i : ι) : Initial 1 (coordinate e i) := by
  refine ⟨_,Oka.Cartan.coord_hol e 0 i 0,fun t v ↦ ?_,?_⟩
  · simp [coord_eq,map_smul]
  rw [coordinate,Weierstrass.coordinate,sub_self]
  exact Ideal.zero_mem _

end ANNS.ChapterIII.VanishingOrder
