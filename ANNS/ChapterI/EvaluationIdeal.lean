module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic

/-! # Finite evaluation support and explicit non-Noetherian witnesses, Exercise I.7 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace ANNS.EvaluationIdeal

variable {R K ι : Type*} [CommRing R] [CommRing K] [Infinite ι]

def support (ev : ι → R →+* K) (f : R) : Set ι := {n | ev n f ≠ 0}

def finiteSupport (ev : ι → R →+* K) : Ideal R where
  carrier := {f | (support ev f).Finite}
  zero_mem' := by simp [support]
  add_mem' := by
    intro f g hf hg
    apply (hf.union hg).subset
    intro n hn
    by_contra h
    simp only [mem_union,not_or,support,mem_ofPred_eq,not_not] at h
    exact hn (by simp [map_add,h.1,h.2])
  smul_mem' := by
    intro r f hf
    apply hf.subset
    intro n hn h
    apply hn
    change ev n (r*f)=0
    rw [map_mul,h,mul_zero]

theorem not_fg (ev : ι → R →+* K) (c : ι → R)
    (hself : ∀ n,ev n (c n) ≠ 0) (hother : ∀ n m,m ≠ n → ev m (c n)=0) :
    ¬ (finiteSupport ev).FG := by
  classical
  rintro ⟨s,hs⟩
  have hsf (f : R) (hf : f ∈ s) : f ∈ finiteSupport ev := by
    rw [← hs]
    exact Ideal.subset_span hf
  let Z : Set ι := ⋃ f ∈ (s : Set R),support ev f
  have hZ : Z.Finite := s.finite_toSet.biUnion (fun f hf ↦ hsf f hf)
  obtain ⟨n,hn⟩ := hZ.exists_notMem
  have hk : finiteSupport ev ≤ RingHom.ker (ev n) := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro f hf
    change ev n f=0
    by_contra he
    exact hn (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,he⟩⟩)
  have hc : c n ∈ finiteSupport ev := by
    apply (Set.finite_singleton n).subset
    intro m hm
    by_contra hmn
    exact hm (hother n m hmn)
  exact hself n (hk hc)

theorem not_noetherian (ev : ι → R →+* K) (c : ι → R)
    (hself : ∀ n,ev n (c n) ≠ 0) (hother : ∀ n m,m ≠ n → ev m (c n)=0) :
    ¬ IsNoetherianRing R := by
  intro h
  let := h
  exact not_fg ev c hself hother (IsNoetherian.noetherian _)

end ANNS.EvaluationIdeal
