module

public import ANNS.ChapterIII.ExhaustionNormalization

/-! # ANNS III.2.185. A smooth plurisubharmonic exhaustion with the prescribed zeros -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1570000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Plurisubharmonic Plurisubharmonic.Space Potentials
open scoped Topology ContDiff
variable {U V : Opens R.space} {Z : Set R.space} {D : Set T.space}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) {f : R ⟶ T}

/-- Pullback of (222). Surjectivity is unnecessary, as is reducedness
    of the target. -/
theorem normalized_pull (r : Reduced R) (p : IsProperMap f.val.base) (a : Outside f D)
    {w : T.space → ℝ} (g : Normalized k D w) :
    Normalized h (f.val.base ⁻¹' D) (w ∘ f.val.base) := by
  let := h.hausdorff
  exact ⟨fun x _ => Potentials.pull_at h (stable_smooth ∞) f (g.smooth _ trivial),
    Potentials.pull_joint h f g.psh (by intro x _; trivial),
    fun x hx => pull_outside h k r a hx (g.strict _ hx),
    exhausts_of_le (fun c => p.isCompact_preimage (closed_levels g.exhausts g.continuous c)),
    fun x => g.nonneg _,fun x => g.zero _⟩

/-- III.2.185, retaining the normalized function on Y and its local
    squared Euclidean norm at each of the marked points. -/
theorem quadratic_exhaustion (r : Reduced R) (u : StronglyOneComplete k)
    (p : IsProperMap f.val.base) (d : D.Finite) (a : Outside f D) :
    ∃ w : T.space → ℝ, Normalized k D w ∧ CkStrictOn (base k) 2 w univ ∧
      (∀ x ∈ D, QuadraticAt (base k) w x) ∧
      Normalized h (f.val.base ⁻¹' D) (w ∘ f.val.base) := by
  obtain ⟨w,g,b,q⟩ := normalized_complete u d
  exact ⟨w,g,b,q,normalized_pull h k r p a g⟩

theorem exhaustion (r : Reduced R) (u : StronglyOneComplete k)
    (p : IsProperMap f.val.base) (d : D.Finite) (a : Outside f D) :
    ∃ v : R.space → ℝ, Normalized h (f.val.base ⁻¹' D) v := by
  obtain ⟨w,_,_,_,g⟩ := quadratic_exhaustion h k r u p d a
  exact ⟨_,g⟩

namespace Normalized
variable {h : IsComplexSpace R} {v : R.space → ℝ} (w : Normalized h Z v)
include w

theorem positive_off (x : R.space) (t : x ∉ Z) : 0 < v x :=
  lt_of_le_of_ne (w.nonneg x) (Ne.symm (fun b => t ((w.zero x).mp b)))

/-- Even closed sublevel sets of all sufficiently small positive heights
    lie inside the specified neighbourhood. -/
theorem cofinal (i : Z ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ≤ δ, {x | v x ≤ ε} ⊆ V := by
  let L := {x | v x ≤ 1} ∩ (V : Set R.space)ᶜ
  have k : IsCompact L :=
    (closed_levels w.exhausts w.continuous 1).inter_right V.isOpen.isClosed_compl
  by_cases e : L.Nonempty
  · obtain ⟨y,hy,b⟩ := k.exists_isMinOn e w.continuous.continuousOn
    have p := w.positive_off y (fun a => hy.2 (i a))
    refine ⟨v y / 2,half_pos p,?_⟩
    intro ε hε x hx
    by_contra z
    have l := (show v x ≤ ε from hx).trans hε
    have m : x ∈ L := ⟨l.trans ((half_lt_self p).le.trans hy.1),z⟩
    exact (not_le_of_gt (l.trans_lt (half_lt_self p))) (b m)
  exact ⟨1,one_pos,fun _ b x hx => Classical.byContradiction fun z =>
    e ⟨x,(show v x ≤ _ from hx).trans b,z⟩⟩

theorem fundamental (i : Z ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Z ⊆ {x | v x < ε} ∧ IsCompact (closure {x | v x < ε}) ∧
        closure {x | v x < ε} ⊆ V := by
  obtain ⟨δ,d,t⟩ := w.cofinal i
  refine ⟨δ,d,fun ε p a => ⟨fun x hx => ((w.zero x).mpr hx).trans_lt p,w.exhausts _,?_⟩⟩
  exact (closure_minimal (fun x hx => (show v x < ε from hx).le)
    (isClosed_le w.continuous continuous_const)).trans (t ε a)
end Normalized

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
