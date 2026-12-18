module

public import Oka.NullIndex
public import Oka.DiscreteSections

/-! A single closed discrete set detects every upper bound of a locally bounded integer function. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {Y : Type} [TopologicalSpace Y] [T1Space Y]

theorem detecting_set (e : Y → ℕ) (h : ∀ p, ∀ᶠ y in 𝓝 p, e y ≤ e p) :
    ∃ E : Set Y, Remmert.Isolated E ∧
      ∀ n : ℕ, (∀ y : E, e y.val ≤ n) ↔ ∀ y, e y ≤ n := by
  let L := {n : ℕ | ∃ p, n < e p}
  choose u hu using fun n : L => n.property
  refine ⟨Set.range u,?_,fun n => ⟨fun hn p => ?_,fun hn y => hn y.val⟩⟩
  · intro p
    have f : {n : L | n.val < e p}.Finite :=
      (Set.finite_Iio (e p)).preimage Subtype.val_injective.injOn
    let T := u '' {n : L | n.val < e p} \ {p}
    have ht : Tᶜ ∈ 𝓝 p :=
      ((f.image u).sdiff.isClosed.isOpen_compl).mem_nhds (fun k => k.2 rfl)
    filter_upwards [ht,h p] with y hy he
    rintro ⟨n,rfl⟩
    by_contra ne
    exact hy ⟨⟨n,(hu n).trans_le he,rfl⟩,ne⟩
  · by_contra! he
    let k : L := ⟨n,p,he⟩
    exact (hu k).not_ge (hn ⟨u k,k,rfl⟩)
end Oka.Grauert.Nullstellensatz
