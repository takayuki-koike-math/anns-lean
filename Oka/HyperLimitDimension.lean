module

public import Oka.HyperLimitSupport
public import Oka.AnalyticDimensionBound

/-! At a point on the support, a stable piece realizes the local dimension of the entire abutment. -/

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
open AnalyticDimension
variable (B : Functions X)

theorem pick_dimension {U V : Set X} (u : IsClosed U) (v : IsClosed V)
    {x : X} (h : x ∈ U ∪ V) :
    (x ∈ U ∧ localDim B (U ∪ V) x ≤ localDim B U x) ∨
      (x ∈ V ∧ localDim B (U ∪ V) x ≤ localDim B V x) := by
  by_cases l : x ∈ U
  · by_cases r : x ∈ V
    · rw [localDim_union]
      rcases le_total (localDim B U x) (localDim B V x) with g|g
      · exact .inr ⟨r,max_le g le_rfl⟩
      · exact .inl ⟨l,max_le le_rfl g⟩
    · exact .inl ⟨l,localDim_mono B ((v.isOpen_compl.eventually_mem r).mono
        fun _ e f => f.resolve_right e)⟩
  · exact .inr ⟨h.resolve_left l,localDim_mono B ((u.isOpen_compl.eventually_mem l).mono
      fun _ e f => f.resolve_left e)⟩

theorem stage_dimension {q : ℤ} {x : X} (t : x ∈ moduleSupport (c.obj q)) :
    ∃ j ∈ Set.Ico a q, x ∈ moduleSupport (c.gr j) ∧
      localDim B (moduleSupport (c.obj q)) x ≤ localDim B (moduleSupport (c.gr j)) x := by
  induction q using Int.inductionOn' (b := a) with
  | zero =>
    rw [Leray.zero_support.mp (c.zero a le_rfl)] at t
    exact t.elim
  | succ q l ih =>
    rw [stage_step] at t ⊢
    rcases pick_dimension B (support_closed _) (support_closed _) t with ⟨h,e⟩|⟨h,e⟩
    · obtain ⟨j,⟨s,u⟩,g,d⟩ := ih h
      exact ⟨j,⟨s,by omega⟩,g,e.trans d⟩
    · exact ⟨q,⟨l,by omega⟩,h,e⟩
  | pred q l _ =>
    rw [Leray.zero_support.mp (c.zero _ (by omega))] at t
    exact t.elim

theorem total_dimension {x : X} (t : x ∈ moduleSupport A) :
    ∃ j ∈ Set.Icc a n, x ∈ moduleSupport (c.gr j) ∧
      localDim B (moduleSupport A) x = localDim B (moduleSupport (c.gr j)) x := by
  rw [← Locality.support_iso c.terminal] at t
  obtain ⟨j,⟨v,w⟩,h,l⟩ := stage_dimension c B t
  rw [Locality.support_iso c.terminal] at l
  exact ⟨j,⟨v,by omega⟩,h,le_antisymm l
    (localDim_mono B (Eventually.of_forall fun _ e => grade_total c j e))⟩
end Oka.Grauert.Hyper
