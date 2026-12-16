module

public import Oka.Shift

/-! Exhaustion by compact bricks. Summable errors in successive lifts suffice for global lifting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}


/-- Open stages lie between consecutive compact bricks. -/
structure Exhaustion (R : Axes V) (D : Opens V) where
  K : ℕ → Set V
  L : ℕ → Opens D
  brick : ∀ n, Brick R (K n)
  inner : ∀ n, K n ⊆ region (L n)
  outer : ∀ n, region (L n) ⊆ K (n+1)
  cover : ∀ x : D, ∃ n, x ∈ L n

namespace Exhaustion
variable (E : Exhaustion R D)
omit [FiniteDimensional ℂ V]

theorem inc (n : ℕ) : E.L n ≤ E.L (n+1) :=
  region_le ((E.outer n).trans (E.inner _))

theorem mono : Monotone E.L := monotone_nat_of_le_succ E.inc

theorem sub (n : ℕ) : E.K n ⊆ D := (E.inner n).trans (region_sub _)

abbrev down (F : AbSheaf D) {n : ℕ} : ASec F (E.L (n+1)) →+ ASec F (E.L n) :=
  rr F (E.inc n)

def Approx (Small : ∀ n, ASec F (E.L n) → Prop) : Prop :=
  ∀ n (s : ASec F (E.L (n+1))), ∃ t : ASec F (E.L (n+2)),
    Small n (E.down F (s - E.down F t))

def Sum (Small : ∀ n, ASec F (E.L n) → Prop) : Prop :=
  ∀ d : ∀ n, ASec F (E.L n), (∀ n, Small n (d n)) →
    ∃ c : ∀ n, ASec F (E.L n), ∀ n, c n = d n + E.down F (c (n+1))

/-- Successive approximation solves the difference equation on the smaller stages. -/
theorem differences {Small : ∀ n, ASec F (E.L n) → Prop} (ha : E.Approx Small)
    (hs : E.Sum Small) (d : ∀ n, ASec F (E.L (n+1))) :
    ∃ c : ∀ n, ASec F (E.L n), ∀ n, c n = E.down F (d n) + E.down F (c (n+1)) := by
  choose next hn using ha
  let p : ∀ n, ASec F (E.L (n+1)) :=
    Nat.rec (motive := fun n => ASec F (E.L (n+1))) 0 (fun n a => next n (d n + a))
  let e : ∀ n, ASec F (E.L n) := fun n => E.down F (d n + p n - E.down F (p (n+1)))
  have he : ∀ n, Small n (e n) := fun n => hn n (d n + p n)
  obtain ⟨c,hc⟩ := hs e he
  refine ⟨fun n => c n - E.down F (p n),?_⟩
  intro n
  dsimp only
  rw [hc n]
  simp only [e,map_sub,map_add]
  abel

variable {S : ShortComplex (AbSheaf D)}

theorem lift_of_stages (s : ASec S.X₃ ⊤) (b : ∀ n, ASec S.X₂ (E.L (n+1)))
    (hb : ∀ n, aa S.g _ (b n) = rr S.X₃ le_top s)
    (d : ∀ n, ASec S.X₁ (E.L (n+1)))
    (hd : ∀ n, aa S.f _ (d n) = E.down S.X₂ (b (n+1)) - b n)
    (c : ∀ n, ASec S.X₁ (E.L n))
    (hc : ∀ n, c n = E.down S.X₁ (d n) + E.down S.X₁ (c (n+1))) :
    ∃ t, aa S.g ⊤ t = s := by
  let u (n : ℕ) := E.down S.X₂ (b n) + aa S.f _ (c n)
  have he (n : ℕ) : E.down S.X₂ (u (n+1)) = u n := by
    dsimp only [u,down]
    rw [hc n,map_add,map_add,← rr_aa,hd,map_sub,rr_aa]
    dsimp only [down]
    abel
  obtain ⟨t,ht⟩ := glue_chain S.X₂ E.L E.mono E.cover u he
  refine ⟨t,rr_eq S.X₃ E.L (fun _ => le_top) (fun x _ => E.cover x) _ _ ?_⟩
  intro n
  rw [rr_aa,ht]
  dsimp only [u,down]
  rw [map_add,aa_zero,add_zero,← rr_aa,hb,rr_rr]

include E in
theorem global_lifts [FiniteDimensional ℂ V] (hS : S.ShortExact) (hf : Splittable R S.X₁)
    {Small : ∀ n, ASec S.X₁ (E.L n) → Prop} (ha : E.Approx Small) (hs : E.Sum Small) :
    Function.Surjective (aa S.g ⊤) := by
  intro s
  have hl (n : ℕ) : ∃ t : ASec S.X₂ (E.L (n+1)), aa S.g _ t = rr S.X₃ le_top s := by
    obtain ⟨W,hw,i,t,ht⟩ := lift_near hS hf s (E.brick (n+2)) (by rw [region_top]; exact E.sub _)
    refine ⟨rr S.X₂ (region_le ((E.outer _).trans hw)) t,?_⟩
    rw [← rr_aa,ht,rr_rr]
  choose b hb using hl
  have hh (n : ℕ) : ∃ t : ASec S.X₁ (E.L (n+1)),
      aa S.f _ t = E.down S.X₂ (b (n+1)) - b n := by
    apply aa_exact hS
    rw [map_sub,← rr_aa,hb,hb,rr_rr,sub_self]
  choose d hd using hh
  obtain ⟨c,hc⟩ := E.differences ha hs d
  exact E.lift_of_stages s b hb d hd c hc

end Exhaustion


omit [FiniteDimensional ℂ V] in
theorem Extends.approx (E : Exhaustion R D) (h : Extends R F) :
    E.Approx (F := F) (fun _ s => s = 0) := by
  intro n s
  obtain ⟨t,W,hw,i,ht⟩ := h (E.brick (n+1)) (E.inner (n+1)) s
  refine ⟨rr F le_top t,?_⟩
  have he := congrArg (rr F (region_le ((E.outer n).trans hw))) ht
  dsimp only [Exhaustion.down]
  rw [map_sub,rr_rr,rr_rr,sub_eq_zero]
  rwa [rr_rr,rr_rr] at he

theorem Extends.vanish (E : Exhaustion R D) (h : Extends R F) (n : ℕ) :
    Subsingleton (F.H (n+1)) := by
  induction n generalizing F with
  | zero =>
    apply vanish_one F
    apply E.global_lifts (step_exact F) h.split (h.approx E)
    intro d hd
    refine ⟨fun _ => 0,fun i => ?_⟩
    simp only [hd,map_zero,add_zero]
  | succ n ih => exact shift_vanish F _ (ih (step_extends h.split))

theorem Splittable.higher (E : Exhaustion R D) (h : Splittable R F) (n : ℕ) :
    Subsingleton (F.H (n+2)) :=
  shift_vanish F (n+1) (Extends.vanish E (step_extends h) n)

theorem acyclic (E : Exhaustion R D) (h : Splittable R F)
    {Small : ∀ n, ASec F (E.L n) → Prop} (ha : E.Approx Small) (hs : E.Sum Small)
    (n : ℕ) : Subsingleton (F.H (n+1)) := by
  cases n with
  | zero => exact vanish_one F (E.global_lifts (step_exact F) h ha hs)
  | succ n => exact h.higher E n

end Oka.Cartan
