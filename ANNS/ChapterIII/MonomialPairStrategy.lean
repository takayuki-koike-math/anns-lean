module

public import ANNS.ChapterIII.MonomialPairPlan

/-! # ANNS III.2.71–72. Center selection confined to the common zero set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open Set
open scoped Classical
set_option maxRecDepth 5000
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}
variable {F : Faces (Option ι)} {C : Finset ι} {k l : ι} {N : ℕ}

variable {w : σ → ι → ℕ} {c : ι → ℕ}

/-- Each monomial has a positive exponent on the proposed stratum. -/
def Hit (w : σ → ι → ℕ) (s : Set ι) : Prop := ∀ a, ∃ i ∈ s, 0 < w a i

/-- The whole component lies in the common zero set. -/
def Common (w : σ → ι → ℕ) (i : ι) : Prop := ∀ a, 0 < w a i

def update (C : Finset ι) (w : σ → ι → ℕ) : σ → Option ι → ℕ :=
  fun a => raise C (w a)

theorem Hit.common (h : Hit w C) : Common (update C w) none := by
  intro a
  obtain ⟨i,hi,hp⟩ := h a
  exact hp.trans_le (Finset.single_le_sum (f := w a) (fun _ _ => Nat.zero_le _) hi)

def Minimum (w : σ → ι → ℕ) (s : Set ι) : Prop :=
  ∃ a, ∀ b, LeOn (w a) (w b) s

/-- A single generator suffices at each point. -/
def Principal (E : Faces ι) (w : σ → ι → ℕ) : Prop :=
  ∀ s ∈ E, Minimum w s

inductive Plan {σ : Type} : {ι : Type} → Faces ι → (σ → ι → ℕ) → Prop
  | finish {ι : Type} {E : Faces ι} {w : σ → ι → ℕ} (h : Principal E w) : Plan E w
  | step {ι : Type} {E : Faces ι} {w : σ → ι → ℕ}
      (C : Finset ι) (hc : 2 ≤ C.card) (hw : Hit w C)
      (next : ∀ F, Refines E C F → Plan F (update C w)) : Plan E w

/-- A monomial contained in the ideal, supported on common components. -/
structure Pivot (E : Faces ι) (w : σ → ι → ℕ) (c : ι → ℕ) : Prop where
  supported : ∀ i, 0 < c i → Common w i
  divides : ∀ s ∈ E, ∃ a, LeOn (w a) c s

theorem Pivot.raise (h : Pivot E w c) (t : Refines E C F) (hc : Hit w C) :
    Pivot F (update C w) (Monomial.raise C c) := by
  constructor
  · intro k hk
    cases k with
    | none => exact hc.common
    | some i => exact h.supported i hk
  intro b hb
  obtain ⟨a,ha,hs,he,_⟩ := t b hb
  obtain ⟨p,hp⟩ := h.divides a ha
  exact ⟨p,hp.raise hs he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
