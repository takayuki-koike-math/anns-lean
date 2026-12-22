module

public import ANNS.ChapterIII.CurveTowerPriority

/-! # ANNS III.2.71–72. A compatible sequence and eventual stabilization of the pullback modules -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

open FiniteChange
open Filter
variable {D : CompactExhaustion R.space}

variable {P : Lifted f (singular R)}

theorem Move.stage (a : Over f (singular R)) (m : Move D P) :
    Over m.edge ∅ ∨ ∃ Z, Stage m.edge Z ∧ Z ⊆ P.projection.val.base ⁻¹' singular R := by
  rcases m.center with h | ⟨y,hy,h,d⟩
  · exact .inl h
  exact .inr ⟨{y},.universal h (point_smooth h.target y) d,
    singleton_subset_iff.mpr (singular_above a P y hy)⟩

theorem Move.over (m : Move D P) : Over m.edge (singular P.object) := by
  rcases m.center with h | ⟨y,hy,h,_⟩
  · exact h.enlarge (theorem_2_52 h.target).2.1 (dense_outside h.target h.targetReduced)
      (empty_subset _)
  exact h.enlarge (theorem_2_52 h.target).2.1 (dense_outside h.target h.targetReduced)
    (singleton_subset_iff.mpr hy)

variable (a : Over f (singular R)) (s : ∀ P : Lifted f (singular R), Move D P)

def chain : ℕ → Lifted f (singular R)
  | 0 => .start a
  | n+1 => (s (chain n)).next

theorem monotone (x : R.space) : Monotone (fun n => level x (chain a s n).eq) :=
  monotone_nat_of_le_succ (fun n => (s (chain a s n)).mono x)

theorem stabilizes (hf : FiniteMap f) (x : R.space) :
    ∀ᶠ n in atTop, ¬ level x (chain a s n).eq < level x (chain a s (n+1)).eq := by
  let g := fun n => level x (chain a s n).eq
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := (acc a.target a.source hf x).has_min
    (range g) ⟨_,0,rfl⟩
  filter_upwards [eventually_ge_atTop m] with n hn he
  exact hm (g (n+1)) ⟨_,rfl⟩ (lt_of_le_of_lt (monotone a s x hn) he)

theorem cleared (hf : FiniteMap f) (hd : ∀ p, localDim R p ≤ 1)
    (j : ℕ) : ∀ᶠ n in atTop, ∀ y ∈ singular (chain a s n).object,
      (chain a s n).projection.val.base y ∉ D j := by
  have hv := Curve.finite_centers a.target a.targetReduced hd (D.isCompact j)
  have h : ∀ᶠ n in atTop, ∀ x ∈ D j ∩ singular R,
      ¬ level x (chain a s n).eq < level x (chain a s (n+1)).eq :=
    hv.eventually_all.mpr fun x _ => stabilizes a s hf x
  filter_upwards [h] with n hn y hy hx
  obtain ⟨x,hx,he⟩ := (s (chain a s n)).advance j y hy hx
  exact hn x hx he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion
