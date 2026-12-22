module

public import ANNS.ChapterIII.ParallelResolve
public import ANNS.ChapterIII.QuotientModelUnique

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

/-- A sequence of modifications with smooth closed centres over W.
No limit, maps from a limit or global bound on the lengths are specified. -/
structure Stages (R : LocRingSpC) (W : Set R.space) where
  analytic : AnalyticSubset R W
  dense : Dense Wᶜ
  level : ℕ → LocRingSpC
  initial : ∀ n, level n ⟶ R
  edge : ∀ n, level (n+1) ⟶ level n
  start : Over (initial 0) ∅
  next : ∀ n, initial (n+1) = edge n ≫ initial n
  stage : ∀ n, Over (edge n) ∅ ∨
    ∃ Z, Stage (edge n) Z ∧ Z ⊆ (initial n).val.base ⁻¹' W

namespace Stages

variable (b : Stages R W)

theorem steps (n : ℕ) : ∃ k ≤ n, Steps (b.initial n) W k := by
  induction n with
  | zero => exact ⟨0,le_rfl,.iso b.start⟩
  | succ n ih =>
    obtain ⟨k,hk,s⟩ := ih
    rw [b.next n]
    rcases b.stage n with h | ⟨Z,h,hz⟩
    · exact ⟨k+0,by omega,s.comp (.iso h)⟩
    exact ⟨k+1,by omega,s.comp (.single h hz)⟩

theorem initial_over (n : ℕ) : Over (b.initial n) W :=
  (b.steps n).choose_spec.2.over b.analytic b.dense

/-- A reduced source, generically outside W, that maps to every stage. -/
def Admits (f : T ⟶ R) : Prop :=
  Reduced T ∧ Dense (f.val.base ⁻¹' Wᶜ) ∧
    ∀ n, ∃ u : T ⟶ b.level n, u ≫ b.initial n = f

variable {b} {f : T ⟶ R}

theorem Admits.restrict (a : b.Admits f) (j : S ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion j.val] : b.Admits (j ≫ f) := by
  refine ⟨ReducedFunctions.reduced_open j a.1,a.2.1.preimage (embedding j).isOpenMap,?_⟩
  intro n
  obtain ⟨u,e⟩ := a.2.2 n
  exact ⟨j ≫ u,by rw [Category.assoc,e]⟩

theorem Admits.unique (a : b.Admits f) (h : IsComplexSpace T)
    {n : ℕ} {u v : T ⟶ b.level n} (hu : u ≫ b.initial n = f)
    (hv : v ≫ b.initial n = f) : u = v := by
  let : T2Space (b.level n).space.toPresheafedSpace := (b.initial_over n).source.hausdorff
  apply ANNS.ChapterIII.SteinCover.QuotientModel.ext_of_reduced h a.1
  have sub : f.val.base ⁻¹' Wᶜ ⊆ {x | u.val.base x = v.val.base x} := by
    intro x hx
    apply (b.initial_over n).away.injective
    · change (u ≫ b.initial n).val.base x ∉ W
      rw [hu]
      exact hx
    · change (u ≫ b.initial n).val.base x = (v ≫ b.initial n).val.base x
      rw [hu,hv]
  exact fun x => closure_minimal sub (isClosed_eq u.val.base.hom.continuous
    v.val.base.hom.continuous) (a.2.1 x)

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
