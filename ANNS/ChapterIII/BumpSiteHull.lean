module

public import ANNS.ChapterIII.BumpRungePair
public import ANNS.ChapterIII.BumpApproximation

/-! # ANNS III.2.181. The supporting polynomial controls the hull of every compact in a cut -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
variable {v₀ : X → ℝ}
open Metric

theorem on_open (V : Opens X) (p : Hol A U u) :
    Hol (onOpen A V) (Open.down V U) (fun y => u y.val) := by
  obtain ⟨s,h⟩ := p
  exact ⟨ρ A.R (Open.cut V U) s,fun x => (A.res (Open.cut V U) _ s).trans (h _)⟩

theorem from_open (s : (onOpen A V).Global) :
    ∃ w : X → ℂ, Hol A V w ∧ ∀ y : V, w y.val = (onOpen A V).val s y := by
  let f : C(V,ℂ) := ⟨_,(onOpen A V).continuous s⟩
  exact ⟨extend f,regular_iff.mp ⟨ρ A.R (Open.up_top V) s,
    fun x => A.res (Open.up_top V) x s⟩,extend_val f⟩

theorem supported_hull {Y : Type} [TopologicalSpace Y] {B : Functions Y}
    {g : Y → ℝ} (s : Supported B g) (m : Continuous g)
    {S : Set Y} (k : IsCompact S) (i : ∀ x ∈ S, g x < 0) :
    ∀ y ∈ B.hull S, g y < 0 := by
  intro y hy
  obtain ⟨f,e,l⟩ := s y
  rcases S.eq_empty_or_nonempty with rfl|h
  · have v := hy f 0 (fun _ h => h.elim)
    exact ((Real.exp_pos _).not_ge (e.symm.trans_le v)).elim
  obtain ⟨x,hx,j⟩ := k.exists_isMaxOn h m.continuousOn
  have q := hy f (Real.exp (g x)) (fun t ht =>
    (l t).trans (Real.exp_le_exp.mpr (j ht)))
  exact (Real.exp_le_exp.mp (e.symm.trans_le q)).trans_lt (i _ hx)

/-- Strict support makes the cut a Runge pair in the ball. -/
theorem site_hull (s : Site A) (m : s.Good v₀) (o : s.Describes v₀ U)
    {L : Set s.dom} (k : IsCompact L) (i : L ⊆ Open.down s.dom U) :
    (onOpen A s.dom).hull L ⊆ Open.down s.dom U := by
  let b := s.b
  have p : PositiveOn s.B (b.pull v₀) (ball b.c b.r) :=
    PositiveOn.mono m ball_subset_closedBall
  have e := (p.supports isOpen_ball (convex_ball b.c b.r)).supported b.pres
    (fun y => y.property.2)
  have q : b.pull v₀ ∘ b.j = fun y : s.dom => v₀ y.val :=
    funext fun y => congrArg v₀ (b.a.e.left_inv y.property.1)
  rw [q] at e
  have f : Continuous (fun y : s.dom => v₀ y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (s.continuousOn m)
  exact fun y hy => (o _ y.property).mpr (supported_hull e f k
    (fun x hx => (o _ x.property).mp (i hx)) y hy)

end ANNS.ChapterIII.Bumping.Runge
