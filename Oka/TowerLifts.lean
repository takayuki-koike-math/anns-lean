module

public import Oka.Polyhedra
public import Oka.OpenRestriction

/-! Pass from acyclicity on open stages to higher vanishing on the union. Degree one is
reduced to approximation with summable errors along the tower. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open Cartan
variable {X : Type} [TopologicalSpace X]
variable {A : Functions X} {U : Opens X} {F : AbSheaf X}
namespace Tower
variable (E : Tower A)


abbrev down (F : AbSheaf X) {n : ℕ} : ASec F (E.L (n+1)) →+ ASec F (E.L n) :=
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

variable {S : ShortComplex (AbSheaf X)}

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


def Acyclic (F : AbSheaf X) : Prop :=
  ∀ n q : ℕ, Subsingleton (((Open.ab (E.P n).outer).obj F).H (q+1))

theorem quotient (h : E.Acyclic F) : E.Acyclic (step F).X₃ := by
  intro n q
  let U := (E.P n).outer
  let S := (step F).map (Open.ab U)
  have hs : S.ShortExact := Open.shortExact U (step_exact F)
  have hi : Subsingleton (S.X₂.H (q+1)) :=
    flasque_acyclic q (Open.flasque U (inj_flasque (Injective.under F)))
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := Sheaf.H.longSequence_exact₃ hs a rfl ((h n (q+1)).elim _ _)
  obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₃ hs b rfl ((h n (q+1)).elim _ _)
  rw [hi.elim x y]

theorem over_outer (h : E.Acyclic S.X₁) (hS : S.ShortExact) (n : ℕ) :
    Function.Surjective (aa S.g (E.P n).outer) := by
  let U := (E.P n).outer
  have hs := lift_of_vanish (Open.shortExact U hS) (h n 0)
  change Function.Surjective (aa S.g (Open.up U ⊤)) at hs
  rwa [le_antisymm (Open.up_le U) (Open.up_top U)] at hs

theorem global_lifts (hS : S.ShortExact) (h : E.Acyclic S.X₁)
    {Small : ∀ n, ASec S.X₁ (E.L n) → Prop} (ha : E.Approx Small) (hs : E.Sum Small) :
    Function.Surjective (aa S.g ⊤) := by
  intro s
  have hl (n : ℕ) : ∃ t : ASec S.X₂ (E.L (n+1)), aa S.g _ t = rr S.X₃ le_top s := by
    obtain ⟨t,ht⟩ := E.over_outer h hS (n+1) (rr S.X₃ le_top s)
    refine ⟨rr S.X₂ (E.P (n+1)).inner_le t,?_⟩
    rw [← rr_aa,ht,rr_rr]
  choose b hb using hl
  have hh (n : ℕ) : ∃ t : ASec S.X₁ (E.L (n+1)),
      aa S.f _ t = E.down S.X₂ (b (n+1)) - b n := by
    refine TopCat.Sheaf.sections_exact_of_left_exact hS.exact hS.mono_f _ ?_
    change aa S.g _ (E.down S.X₂ (b (n+1)) - b n) = 0
    rw [map_sub,← rr_aa,hb,hb,rr_rr,sub_self]
  choose d hd using hh
  obtain ⟨c,hc⟩ := E.differences ha hs d
  exact E.lift_of_stages s b hb d hd c hc


theorem exact_approx (h : E.Acyclic F) : E.Approx (F := (step F).X₃) (fun _ s => s = 0) := by
  intro n s
  obtain ⟨t,ht⟩ := E.over_outer h (step_exact F) n (rr (step F).X₃ (E.space n) s)
  obtain ⟨u,hu⟩ := injective_surj (Injective.under F) le_top t
  refine ⟨aa (step F).g _ (rr (step F).X₂ le_top u),?_⟩
  dsimp only [down]
  rw [map_sub,sub_eq_zero,rr_aa,rr_aa,rr_rr,rr_rr]
  have hh := congrArg (rr (step F).X₃ (E.P n).inner_le) ht
  rw [rr_aa,rr_rr,← hu,rr_rr] at hh
  exact hh.symm

theorem higher (h : E.Acyclic F) (q : ℕ) : Subsingleton (F.H (q+2)) := by
  induction q generalizing F with
  | zero =>
    apply shift_vanish
    apply vanish_one
    apply E.global_lifts (step_exact _) (E.quotient h) (E.exact_approx h)
    intro d hd
    refine ⟨fun _ => 0,fun i => ?_⟩
    simp only [hd,map_zero,add_zero]
  | succ q ih => exact shift_vanish _ _ (ih (E.quotient h))

theorem vanish (h : E.Acyclic F) {Small : ∀ n, ASec F (E.L n) → Prop}
    (ha : E.Approx Small) (hs : E.Sum Small) (q : ℕ) : Subsingleton (F.H (q+1)) := by
  cases q with
  | zero => exact vanish_one F (E.global_lifts (step_exact F) h ha hs)
  | succ n => exact E.higher h n

end Tower

end Oka.Stein
