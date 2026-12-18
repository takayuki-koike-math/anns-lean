module

public import ANNS.ChapterIII.SheetOpenness
public import Mathlib.Data.Set.Card

/-! # ANNS III.2.43. Fibre cardinality at regular and exceptional values of an open finite map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

variable {p : B}

theorem count_lower (h : FiniteAt π Z p) (hl : ∀ z ∈ Points π Z p, Lifts π Z z) :
    ∀ᶠ y in 𝓝 p, (Points π Z y).Finite → (Points π Z p).ncard ≤ (Points π Z y).ncard := by
  let : Finite (Points π Z p) := h.finite
  obtain ⟨S⟩ := h.separation
  have he (q : Points π Z p) : ∀ᶠ y in 𝓝 p, ∃ z ∈ Points π Z y, z ∈ S.U q := by
    have he := hl _ q.property ((S.isOpen q).eventually_mem (S.mem q))
    rwa [q.property.2] at he
  filter_upwards [Filter.eventually_all.mpr he] with y hy hf
  let : Finite (Points π Z y) := hf
  choose f hf' hU using hy
  exact Nat.card_le_card_of_injective (fun q ↦ (⟨f q,hf' q⟩ : Points π Z y))
    fun q r e ↦ S.unique q r _ (hU q) (by rw [show f q = f r from congrArg Subtype.val e]; exact hU r)

theorem count_upper (h : FiniteAt π Z p) (hl : ∀ z ∈ Points π Z p, LocalSheet π Z z) :
    ∀ᶠ y in 𝓝 p, (Points π Z y).ncard ≤ (Points π Z p).ncard := by
  let : Finite (Points π Z p) := h.finite
  obtain ⟨S⟩ := h.separation
  have he (q : Points π Z p) :
      ∀ᶠ y in 𝓝 p, (Points π Z y ∩ S.U q).Subsingleton := by
    obtain ⟨_,s,_,_,_,hv⟩ := hl _ q.property
    filter_upwards [S.small q hv] with y hy
    intro z hz w hw
    have hz' := hy z ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩ hz.1.1
    have hw' := hy w ⟨⟨hw.1.1,hw.2⟩,hw.1.2⟩ hw.1.1
    rw [hz.1.2] at hz'
    rw [hw.1.2] at hw'
    exact hz'.symm.trans hw'
  filter_upwards [S.cover,Filter.eventually_all.mpr he] with y hy he'
  choose f hf using fun z : Points π Z y ↦ hy z z.property
  apply Nat.card_le_card_of_injective f
  intro z w heq
  exact Subtype.ext (he' (f w) ⟨z.property,heq ▸ hf z⟩ ⟨w.property,hf w⟩)

theorem count_eq (h : FiniteAt π Z p) (hl : ∀ z ∈ Points π Z p, LocalSheet π Z z)
    (hf : ∀ᶠ y in 𝓝 p, FiniteAt π Z y) :
    ∀ᶠ y in 𝓝 p, (Points π Z y).ncard = (Points π Z p).ncard := by
  filter_upwards [count_lower h (fun _ hz ↦ (hl _ hz).lifts),count_upper h hl,hf]
    with y h1 h2 hy using le_antisymm h2 (h1 hy.finite)

end ANNS.ChapterIII.Parametrization
