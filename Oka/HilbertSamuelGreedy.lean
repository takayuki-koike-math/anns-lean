module

public import Oka.AnalyticJetLength

/-! Selecting a basis by taking the first independent columns with respect to an injective priority on a finite set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {α β V : Type} [LinearOrder β] [AddCommGroup V] [Module ℂ V]
variable {v : α → V} {p : α → β} {S F : Set α}

open Submodule

def earlier (p : α → β) (S : Set α) (i : α) := {j ∈ S | p j < p i}

def keep (v : α → V) (p : α → β) (S : Set α) (i : α) : Prop :=
  v i ∉ span ℂ (v '' earlier p S i)

theorem independent (h : Function.Injective p) (s : Finset α)
    (a : ∀ i ∈ s, keep v p (s : Set α) i) :
    LinearIndepOn ℂ v (s : Set α) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [Finset.coe_empty]
      exact linearIndepOn_empty _ _
    obtain ⟨i,t,l⟩ := s.exists_max_image p hs
    have u : LinearIndepOn ℂ v (↑(s.erase i) : Set α) := by
      apply ih _ (Finset.erase_ssubset t)
      intro j hj w
      apply a j (Finset.mem_of_mem_erase hj)
      refine span_mono (image_mono ?_) w
      exact fun _ e => ⟨Finset.mem_of_mem_erase e.1,e.2⟩
    have e : v i ∉ span ℂ (v '' (↑(s.erase i) : Set α)) := by
      intro w
      apply a i t
      refine span_mono (image_mono ?_) w
      intro j hj
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp hj
      exact ⟨m,(l j m).lt_of_ne (fun z => ne (h z))⟩
    have b := u.insert e
    rw [← Finset.coe_insert,Finset.insert_erase t] at b
    exact b

theorem span_selected (f : S.Finite) (a : ∀ i ∈ S, keep v p S i → i ∈ F) :
    span ℂ (v '' S) ≤ span ℂ (v '' F) := by
  let B := {i ∈ S | v i ∉ span ℂ (v '' F)}
  have b : B.Finite := f.subset (fun _ u => u.1)
  apply span_le.mpr
  rintro _ ⟨i,t,rfl⟩
  by_contra z
  obtain ⟨j,m,l⟩ := b.toFinset.exists_min_image p
    ⟨i,b.mem_toFinset.mpr ⟨t,z⟩⟩
  obtain ⟨u,e⟩ := b.mem_toFinset.mp m
  apply e
  apply subset_span
  refine ⟨j,a j u ?_,rfl⟩
  intro w
  apply e
  refine (span_le.mpr ?_ : span ℂ (v '' earlier p S j) ≤ span ℂ (v '' F)) w
  rintro _ ⟨k,⟨d,r⟩,rfl⟩
  by_contra g
  exact r.not_ge (l k (b.mem_toFinset.mpr ⟨d,g⟩))

theorem count_basis (h : Function.Injective p) (f : S.Finite) (u : F ⊆ S)
    (a : ∀ i ∈ S, i ∈ F ↔ keep v p S i) (b : span ℂ (v '' S) = ⊤) :
    Module.finrank ℂ V = F.ncard := by
  have c := f.subset u
  have t : LinearIndepOn ℂ v F := by
    rw [← c.coe_toFinset]
    apply independent h
    rw [c.coe_toFinset]
    intro i e
    have k := c.mem_toFinset.mp e
    refine fun w => (a i (u k)).mp k (span_mono (image_mono ?_) w)
    exact fun _ l => ⟨u l.1,l.2⟩
  have s : ⊤ ≤ span ℂ (v '' F) := b ▸ span_selected f (fun i e => (a i e).mpr)
  rw [Set.image_eq_range] at s
  let _ := c.fintype
  exact (Module.finrank_eq_card_basis
    (Module.Basis.mk (v := fun i : F => v i) t s)).trans Nat.card_eq_fintype_card.symm
end Oka.Grauert.HilbertSamuel
