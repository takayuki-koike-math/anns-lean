module

public import ANNS.Riemann.BoundaryPartition

/-!
# Half-edges of a family of marked arcs

Choose a parametrization once per arc, independently of any incident disc.
Each half runs from the midpoint to a marked tip. Two parameters give the
same point precisely when they agree in time and agree on all the vertices
whose weights are nonzero.
-/

@[expose] public section
noncomputable section

namespace ANNS.Riemann

open Set

variable {X : Type*} [TopologicalSpace X] {M : Set X} {F : Set (Set X)}

/-- Every arc has precisely its endpoints marked, and distinct arcs
intersect only in the marked set. -/
structure EdgeFamily (M : Set X) (F : Set (Set X)) : Prop where
  arc : ∀ L ∈ F, IsMarkedArc M L
  meet : ∀ L ∈ F, ∀ J ∈ F, L ≠ J → L ∩ J ⊆ M

namespace EdgeFamily

/-- At time zero each branch starts halfway along the chosen parametrization.
The false branch runs backwards and the true branch runs forwards. -/
def halfTime (b : Bool) (t : unitInterval) : unitInterval :=
  ⟨if b then (1 + t.val) / 2 else (1 - t.val) / 2, by
    have ht := t.property
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
      constructor <;> linarith [ht.1, ht.2]⟩

theorem halfTime_continuous (b : Bool) : Continuous (halfTime b) := by
  unfold halfTime
  apply Continuous.subtype_mk
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem halfTime_endpoint (b : Bool) (t : unitInterval) :
    halfTime b t = 0 ∨ halfTime b t = 1 ↔ t = 1 := by
  have hz : (0 : unitInterval).val = 0 := rfl
  have ho : (1 : unitInterval).val = 1 := rfl
  cases b <;> simp only [Subtype.ext_iff, halfTime, hz, ho, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro (ht | ht) <;> linarith [t.property.1]
    · intro ht
      left
      linarith
  · constructor
    · rintro (ht | ht) <;> linarith [t.property.1]
    · intro ht
      right
      linarith

theorem halfTime_eq_iff (b c : Bool) (t u : unitInterval) :
    halfTime b t = halfTime c u ↔ t = u ∧ (t ≠ 0 → b = c) := by
  constructor
  · intro he
    have hv := congrArg Subtype.val he
    have hv' : (if b then (1 + t.val) / 2 else (1 - t.val) / 2) =
        (if c then (1 + u.val) / 2 else (1 - u.val) / 2) := hv
    have htu : t = u := by
      apply Subtype.ext
      cases b <;> cases c <;> simp at hv' <;> linarith [t.property.1, u.property.1]
    refine ⟨htu, ?_⟩
    intro ht
    subst u
    by_contra hbc
    apply ht
    apply Subtype.ext
    change t.val = 0
    cases b <;> cases c <;> simp at hbc hv' <;> linarith
  · rintro ⟨rfl, hbc⟩
    by_cases ht : t = 0
    · subst t
      apply Subtype.ext
      simp [halfTime]
    · rw [hbc ht]

/-- The two affine branches together attain every parameter on the original arc. -/
theorem halfTime_cover (u : unitInterval) : ∃ b t, halfTime b t = u := by
  rcases le_total (2 * u.val) 1 with h | h
  · have ht : 1 - 2 * u.val ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.property.1]⟩
    refine ⟨false, ⟨_, ht⟩, Subtype.ext ?_⟩
    change (1 - (1 - 2 * u.val)) / 2 = u.val
    ring
  · have ht : 2 * u.val - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.property.2]⟩
    refine ⟨true, ⟨_, ht⟩, Subtype.ext ?_⟩
    change (1 + (2 * u.val - 1)) / 2 = u.val
    ring

variable (h : EdgeFamily M F)

/-- Both halves use this same choice of the original arc. -/
def param (L : F) : unitInterval → X := (h.arc L.val L.property).choose

theorem param_spec (L : F) : Continuous (h.param L) ∧ Function.Injective (h.param L) ∧
    range (h.param L) = L.val ∧ ∀ t, h.param L t ∈ M ↔ t = 0 ∨ t = 1 :=
  (h.arc L.val L.property).choose_spec

def half (L : F) (b : Bool) (t : unitInterval) : X := h.param L (halfTime b t)

theorem half_mem (L : F) (b : Bool) (t : unitInterval) : h.half L b t ∈ L.val :=
  (h.param_spec L).2.2.1 ▸ mem_range_self (halfTime b t)

theorem half_continuous (L : F) (b : Bool) : Continuous (h.half L b) :=
  (h.param_spec L).1.comp (halfTime_continuous b)

theorem half_cover (L : F) (x : X) (hx : x ∈ L.val) : ∃ b t, h.half L b t = x := by
  have hm : x ∈ range (h.param L) := by rwa [(h.param_spec L).2.2.1]
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨b, t, rfl⟩ := halfTime_cover u
  exact ⟨b, t, rfl⟩

theorem half_marked_iff (L : F) (b : Bool) (t : unitInterval) :
    h.half L b t ∈ M ↔ t = 1 :=
  ((h.param_spec L).2.2.2 _).trans (halfTime_endpoint b t)

/-- The terminal marked point of the selected half. -/
def tip (L : F) (b : Bool) : M := ⟨h.half L b 1, (h.half_marked_iff L b 1).mpr rfl⟩

theorem half_one (L : F) (b : Bool) : h.half L b 1 = (h.tip L b).val := rfl

theorem half_zero (L : F) (b c : Bool) : h.half L b 0 = h.half L c 0 :=
  congrArg (h.param L) ((halfTime_eq_iff b c 0 0).mpr ⟨rfl, fun hn => (hn rfl).elim⟩)

theorem tip_injective (L : F) : Function.Injective (h.tip L) := by
  intro b c he
  have htime : halfTime b 1 = halfTime c 1 :=
    (h.param_spec L).2.1 (congrArg Subtype.val he)
  exact ((halfTime_eq_iff b c 1 1).mp htime).2 one_ne_zero

/-- Away from time one the carrying arc is determined. Away from time
zero the marked tip is determined, even if several arcs share that tip. -/
theorem half_eq_iff (L J : F) (b c : Bool) (t u : unitInterval) :
    h.half L b t = h.half J c u ↔
      t = u ∧ (t ≠ 1 → L = J) ∧ (t ≠ 0 → h.tip L b = h.tip J c) := by
  constructor
  · intro he
    by_cases ht : t = 1
    · have hu : u = 1 := (h.half_marked_iff J c u).mp
        (he ▸ (h.half_marked_iff L b t).mpr ht)
      subst t
      subst u
      exact ⟨rfl, fun hn => (hn rfl).elim, fun _ => Subtype.ext he⟩
    · have hL : L = J := by
        apply Subtype.ext
        by_contra hn
        apply ht
        exact (h.half_marked_iff L b t).mp (h.meet _ L.property _ J.property hn
          ⟨h.half_mem L b t, he.symm ▸ h.half_mem J c u⟩)
      subst J
      have htime := (halfTime_eq_iff b c t u).mp ((h.param_spec L).2.1 he)
      exact ⟨htime.1, fun _ => rfl, fun hn => congrArg (h.tip L) (htime.2 hn)⟩
  · rintro ⟨rfl, hL, hb⟩
    by_cases ht : t = 1
    · subst t
      exact congrArg Subtype.val (hb one_ne_zero)
    · obtain rfl := hL ht
      exact congrArg (h.param L)
        ((halfTime_eq_iff b c t t).mpr ⟨rfl, fun hn => h.tip_injective L (hb hn)⟩)

end EdgeFamily
end ANNS.Riemann
