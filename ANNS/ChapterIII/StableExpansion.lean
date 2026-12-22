module

public import ANNS.ChapterIII.StablePosition

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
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

namespace Schedule

open Position

/-- Extending any finite sequence that is already good near K.
Only a finite sequence with centres avoiding K is requested. -/
def Expand (R : LocRingSpC) (W : Set R.space) : Prop :=
  ∀ x : Position R, x.Finite W →
    ∀ K L : Set R.space, IsCompact K → IsCompact L → K ⊆ L →
      (K = ∅ ∨ x.Nice W K) →
      ∃ (Y : LocRingSpC) (g : Y ⟶ x.obj) (k : ℕ),
        ∃ a : Steps g (x.proj.val.base ⁻¹' (W \ K)) k,
          Position.Nice ⟨Y,g ≫ x.proj,(steps_source a).1,(steps_source a).2⟩ W L

/-- The compact exhaustion starts with the empty set. -/
def radius (C : CompactExhaustion R.space) : ℕ → Set R.space
  | 0 => ∅
  | n+1 => C n

variable (C : CompactExhaustion R.space)

theorem radius_mono : Monotone (radius (R := R) C) := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · exact empty_subset _
  exact C.subset (Nat.le_succ n)

theorem radius_compact (n : ℕ) : IsCompact (radius (R := R) C n) := by
  cases n with
  | zero => exact isCompact_empty
  | succ n => exact C.isCompact n

def Checkpoint (W : Set R.space) (n : ℕ) (x : Position R) : Prop :=
  x.Finite W ∧ (n = 0 ∨ x.Nice W (radius (R := R) C n))

def Edge (W : Set R.space) (n : ℕ) := Move (R := R) (W \ radius (R := R) C n)

theorem Expand.extend (h : Expand R W) :
    Extend (Edge C W) (Checkpoint C W) := by
  rintro n x ⟨hx,hn⟩
  have a : radius (R := R) C n = ∅ ∨ x.Nice W (radius (R := R) C n) := by
    rcases hn with rfl | hn
    · exact Or.inl rfl
    exact Or.inr hn
  obtain ⟨Y,g,k,u,hu⟩ := h x hx _ _ (radius_compact C n) (C.isCompact n)
    (radius_mono C (Nat.le_succ n)) a
  obtain ⟨m,s⟩ := steps_segment u x.proj x.complex x.reduced subset_rfl
  obtain ⟨l,t⟩ := hx
  have w := u.enlarge (preimage_mono (show W \ radius (R := R) C n ⊆ W from sdiff_subset))
  exact ⟨_,m,s,⟨_,t.comp w⟩,Or.inr hu⟩

/-- The actual one-step modifications are now indexed by ℕ. -/
theorem Expand.sequence (h : Expand R W) (hc : IsComplexSpace R) (hr : Reduced R) :
    ∃ (u : ℕ → Position R) (k : ℕ → ℕ),
      Over (u 0).proj ∅ ∧ Monotone k ∧
      (∀ j, Edge C W (k j) (u j) (u (j+1))) ∧
      ∀ n, ∃ j ≥ n, k j = n ∧ Checkpoint C W n (u j) := by
  let x : Position R := ⟨R,𝟙 _,hc,hr⟩
  have p : Checkpoint C W 0 x := ⟨⟨0,Steps.identity hc hr _⟩,Or.inl rfl⟩
  obtain ⟨u,k,e,t,g,a⟩ := schedule (h.extend C) (fun _ _ => move_self _ _) p
  exact ⟨u,k,by rw [e]; exact identity_over hc hr,t,g,a⟩

end Schedule


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
