module

public import ANNS.ChapterIII.AffineFlags

/-! # Barycentric expansion by descent along the face relation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walls

variable {A : Walls E J} {x y z : E} {i j : J} {p q : A.Label}

variable {s t : Finset A.Label} {w z : A.Label → ℝ}


theorem single (q : A.Label) : ∃ s w, Chain s ∧ (∀ p ∈ s, p ≤ q) ∧
    Carried w s ∧ value s w = center q := by
  let s : Finset A.Label := {q}
  refine ⟨s,barycenter s,?_,?_,Carried.single (barycenter_mem _ (Finset.singleton_nonempty _)),?_⟩
  · intro p hp u hu
    rw [Finset.mem_singleton.mp hp,Finset.mem_singleton.mp hu]
    exact Or.inl le_rfl
  · intro p hp
    exact (Finset.mem_singleton.mp hp).le
  simp [value,s,barycenter]

theorem extend (h : Chain s) (hl : ∀ p ∈ s, p < q) (hw : Carried w s)
    {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ t z, Chain t ∧ (∀ p ∈ t, p ≤ q) ∧ Carried z t ∧
      value t z = (1 - b) • center q + b • value s w := by
  let z (p : A.Label) := if p = q then 1 - b else b * w p
  have hn : q ∉ s := fun h => (hl _ h).false
  have hz : z q = 1 - b := ite_eq_left rfl
  have he (p : A.Label) (hp : p ∈ s) : z p = b * w p :=
    ite_eq_right (hl _ hp).ne
  refine ⟨insert q s,z,?_,?_,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl|hu'
    · rcases Finset.mem_insert.mp hv with rfl|hv
      · exact Or.inl le_rfl
      exact Or.inr (hl v hv).le
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Or.inl (hl u hu').le
    exact h _ hu' _ hv
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact le_rfl
    exact (hl _ hu).le
  · intro u
    exact ite_nonneg (sub_nonneg.mpr hb'.le) (mul_nonneg hb.le (hw.1.1 _))
  · intro u hu
    rw [Finset.mem_insert,not_or] at hu
    simp [z,hu.1,hw.1.2.1 u hu.2]
  · rw [Finset.sum_insert hn,hz,Finset.sum_congr rfl he,← Finset.mul_sum,hw.1.2.2,mul_one,
      sub_add_cancel]
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact (sub_pos.mpr hb').trans_eq hz.symm
    exact (mul_pos hb (hw.2 _ hu)).trans_eq (he u hu).symm
  unfold value
  rw [Finset.sum_insert hn,hz,Finset.smul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun u hu => by rw [he u hu,mul_smul]))

theorem Regular.expansion (h : A.Regular) (x : E) :
    ∃ s w, Chain s ∧ (∀ p ∈ s, p ≤ A.code x) ∧ Carried w s ∧ value s w = x := by
  by_cases hx : x = center (A.code x)
  · obtain ⟨s,w,hc,hl,hw,hv⟩ := single (A.code x)
    exact ⟨s,w,hc,hl,hw,hv.trans hx.symm⟩
  obtain ⟨y,b,hy,hb,hb',he⟩ := h.boundary rfl hx
  obtain ⟨s,w,hc,hl,hw,hv⟩ := h.expansion y
  obtain ⟨t,z,ht,ht',hz,hz'⟩ := extend hc
    (fun p hp => lt_of_le_of_lt (hl p hp) hy) hw hb hb'
  exact ⟨t,z,ht,ht',hz,hz'.trans (by rw [hv,he])⟩
termination_by (Iic (A.code x)).ncard
decreasing_by exact h.rank hy

end Walls
end ANNS.ChapterIII.Triangulations
