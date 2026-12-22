module

public import ANNS.ChapterIII.UedaNormalized
public import ANNS.ChapterIII.UedaBounded

/-! # ANNS III.2.204. Actual suprema, including zero and empty intersections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Metric
set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter
open scoped Topology
variable {X J I : Type} [TopologicalSpace X] {A : Atlas X} {U : J → Opens X}
variable {x y : X} {f : X → ℂ}

variable {a : J → X → ℂ} {t : J → J → X → ℂ} {B : ℝ}

def sizes (U : J → Opens X) (a : J → X → ℂ) : Set ℝ :=
  insert 0 {r | ∃ j x, x ∈ U j ∧ ‖a j x‖ = r}

def supNorm (U : J → Opens X) (a : J → X → ℂ) : ℝ := sSup (sizes U a)

def doubles (U : J → Opens X) (i : J × J) : Opens X := U i.1 ⊓ U i.2

def delta (t : J → J → X → ℂ) (a : J → X → ℂ) (i : J × J) (x : X) : ℂ :=
  t i.1 i.2 x * a i.2 x - a i.1 x

theorem nonempty_sizes (U : J → Opens X) (a : J → X → ℂ) : (sizes U a).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem bounded_sizes (hb : 0 ≤ B) (h : ∀ j x, x ∈ U j → ‖a j x‖ ≤ B) :
    BddAbove (sizes U a) := by
  refine ⟨B,?_⟩
  rintro r (rfl|⟨j,x,hx,rfl⟩)
  · exact hb
  exact h j x hx

theorem norm_nonneg' (h : BddAbove (sizes U a)) : 0 ≤ supNorm U a :=
  le_csSup h (Or.inl rfl)

theorem norm_le_sup (h : BddAbove (sizes U a)) {j : J} (hx : x ∈ U j) :
    ‖a j x‖ ≤ supNorm U a := le_csSup h (Or.inr ⟨j,x,hx,rfl⟩)

theorem sup_le_bound (hb : 0 ≤ B) (h : ∀ j x, x ∈ U j → ‖a j x‖ ≤ B) :
    supNorm U a ≤ B := by
  apply csSup_le (nonempty_sizes _ _)
  rintro r (rfl|⟨j,x,hx,rfl⟩)
  · exact hb
  exact h j x hx

theorem residual_iff (h : 0 ≤ B) :
    Residual U t a B ↔ BddAbove (sizes (doubles U) (delta t a)) ∧
      supNorm (doubles U) (delta t a) ≤ B := by
  constructor
  · intro k
    have e : ∀ i x, x ∈ doubles U i → ‖delta t a i x‖ ≤ B :=
      fun i x hx => k i.1 i.2 x hx.1 hx.2
    exact ⟨bounded_sizes h e,sup_le_bound h e⟩
  rintro ⟨k,e⟩ i j x hi hj
  exact (norm_le_sup k (j := (i,j)) (x := x) ⟨hi,hj⟩).trans e

theorem residual_sup (h : BddAbove (sizes (doubles U) (delta t a))) :
    Residual U t a (supNorm (doubles U) (delta t a)) :=
  (residual_iff (norm_nonneg' h)).mpr ⟨h,le_rfl⟩

theorem sup_finite [CompactSpace X] [Nonempty X] (hc : ∀ x, ∃ i, x ∈ U i)
    (ha : Hol A U a) (ht : Unitary U t) (hb : 0 ≤ B) (e : Residual U t a B) :
    BddAbove (sizes U a) ∧
    ∀ ε : ℝ, 0 < ε → ∃ j x, x ∈ U j ∧ supNorm U a - ε < ‖a j x‖ := by
  obtain ⟨M,hM,k,d⟩ := cochain_sup (fun i => (U i : Set X)) (fun i => (U i).isOpen)
    hc a (fun i x hx => (ha i x hx).continuousAt.continuousWithinAt) B hb
    (fun _ _ _ hx hy => norm_compare ht e hx hy)
  refine ⟨bounded_sizes hM k,fun ε hε => ?_⟩
  obtain ⟨i,x,hx,d'⟩ := d ε hε
  exact ⟨i,x,hx,(sub_le_sub (sup_le_bound hM k) (le_refl ε)).trans_lt d'⟩

end ANNS.ChapterIII.UedaEstimate
