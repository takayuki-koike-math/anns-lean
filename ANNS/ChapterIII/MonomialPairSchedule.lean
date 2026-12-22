module

public import ANNS.ChapterIII.MonomialPairFinite

/-! # ANNS III.2.71–72. A finite schedule independent of the incidence created at each subsequent step -/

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

def possible (E : Faces ι) (C : Finset ι) : Faces (Option ι) :=
  {b | ∃ a ∈ E, (∀ i, some i ∈ b → i ∈ a) ∧
    (none ∈ b → (C : Set ι) ⊆ a) ∧ ∃ i ∈ C, some i ∉ b}

theorem possible_refines (E : Faces ι) (C : Finset ι) : Refines E C (possible E C) :=
  fun _ h => h

theorem Refines.subset {G : Faces ι} (h : Refines E C F) (e : E ⊆ G) : F ⊆ possible G C := by
  intro s hs
  obtain ⟨a,ha,h'⟩ := h s hs
  exact ⟨a,e ha,h'⟩

/-- After choosing each center the next problem uses all permitted
incidences at once. The sequence can be chosen before constructing any
of the spaces, with vacuous steps allowed when a center is empty. -/
inductive Schedule {σ : Type} : {ι : Type} → Faces ι → (σ → ι → ℕ) → ℕ → Prop
  | finish {ι : Type} {E : Faces ι} {w : σ → ι → ℕ} (h : Principal E w) :
      Schedule E w 0
  | step {ι : Type} {E : Faces ι} {w : σ → ι → ℕ} {n : ℕ}
      (C : Finset ι) (hc : 2 ≤ C.card) (hw : Hit w C)
      (next : Schedule (possible E C) (update C w) n) : Schedule E w (n+1)

theorem Plan.schedule (d : Plan E w) : ∃ n, Schedule E w n := by
  induction d with
  | finish h => exact ⟨0,.finish h⟩
  | @step ι E w C hc hw _ ih =>
    obtain ⟨n,hn⟩ := ih _ (possible_refines E C)
    exact ⟨n+1,.step C hc hw hn⟩

theorem Schedule.subset {n : ℕ} (d : Schedule E w n) :
    ∀ {A : Faces ι}, A ⊆ E → Schedule A w n := by
  induction d with
  | finish h =>
    intro A ha
    exact .finish fun s hs => h s (ha hs)
  | step C hc hw _ ih =>
    intro A ha
    exact .step C hc hw (ih ((possible_refines A C).subset ha))

theorem finite_schedule [Finite ι] [Finite σ] [Nonempty σ] (E : Faces ι) (w : σ → ι → ℕ) :
    ∃ n, Schedule E w n :=
  (finite_plan E w).schedule

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
