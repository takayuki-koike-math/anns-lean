module

public import Oka.HyperPageSupport
public import Oka.LeraySectionSupport
public import Oka.HyperCompositeDimension

/-! The support of the abutment is precisely the union of the supports of its stable terms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} R)} {a n : ℤ} {A : SheafOfModules.{0} R}
variable (c : Convergence E a n A)

theorem support_shortExact_eq (T : ShortComplex (SheafOfModules.{0} R)) (h : T.ShortExact) :
    moduleSupport T.X₂ = moduleSupport T.X₁ ∪ moduleSupport T.X₃ := by
  have := h.mono_f
  have := h.epi_g
  apply Set.Subset.antisymm
  · intro x hx
    by_contra g
    exact Reduction.exact_support h.exact (fun e => g (.inl e)) (fun e => g (.inr e)) hx
  · exact union_subset (mono_support T.f) (Parameter.epi_support _ T.g)

theorem stage_step (q : ℤ) : moduleSupport (c.obj (q+1)) =
    moduleSupport (c.obj q) ∪ moduleSupport (c.gr q) := support_shortExact_eq _ (c.exact q)

theorem stage_mem {q : ℤ} {x : X} (t : x ∈ moduleSupport (c.obj q)) :
    ∃ j ∈ Set.Ico a q, x ∈ moduleSupport (c.gr j) := by
  induction q using Int.inductionOn' (b := a) with
  | zero =>
    rw [Leray.zero_support.mp (c.zero a le_rfl)] at t
    exact t.elim
  | succ q l ih =>
    rw [stage_step] at t
    rcases t with h|h
    · obtain ⟨j,⟨s,u⟩,g⟩ := ih h
      exact ⟨j,⟨s,by omega⟩,g⟩
    · exact ⟨q,⟨l,by omega⟩,h⟩
  | pred q l _ =>
    rw [Leray.zero_support.mp (c.zero _ (by omega))] at t
    exact t.elim

theorem total_mem (x : X) : x ∈ moduleSupport A ↔
    ∃ j ∈ Set.Icc a n, x ∈ moduleSupport (c.gr j) := by
  constructor
  · intro t
    rw [← Locality.support_iso c.terminal] at t
    obtain ⟨j,⟨v,w⟩,h⟩ := stage_mem c t
    exact ⟨j,⟨v,by omega⟩,h⟩
  · rintro ⟨j,_,h⟩
    exact grade_total c j h
end Oka.Grauert.Hyper

