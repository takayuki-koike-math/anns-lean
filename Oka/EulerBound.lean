module

public import Oka.EulerSum

/-! Uniform vanishing in high degrees follows from the same bounded presentation, with no properness assumption on the ambient spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {C : Tower S} {h : ℕ → Y → ℕ} {m : ℕ}

abbrev AllDegrees (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
    (C : Tower S) (O : Opens Y) (h : ℕ → Y → ℕ) : Prop :=
  ∀ q : ℕ, Computes D c C O q (h q)

variable {D c}

theorem AllDegrees.vanish (w : AllDegrees D c C O h) (hb : Bounded C m)
    (hp : p ∈ O) (j : ℕ) (hj : m ≤ j) : h j p = 0 := by
  let _ := StalkRing.ring D p
  let R := stalk S p
  let E := cochains D c C p
  have s : Presents E j ⊥ (0 : (Empty → R) →ₗ[R] (Empty → R))
      (0 : (Empty → R) →ₗ[R] (Empty → R)) :=
    ⟨Block.blank E j,Block.blank E (j+1),rfl,rfl,Step.blank _ (hb.at_stalk D c p j hj),
      .top _ (fun i hi => hb.at_stalk D c p i (by omega))⟩
  have e : Evaluates (StalkRing.eval D p) (0 : (Empty → R) →ₗ[R] (Empty → R))
      (0 : (Empty → ℂ) →ₗ[ℂ] (Empty → ℂ)) := fun _ => Subsingleton.elim _ _
  have t := w j p hp s e e
  rw [Fintype.card_empty] at t
  omega

theorem Calculates.bound (r : Calculates D c h p) :
    ∃ m, ∀ᶠ y in 𝓝 p, ∀ i ≥ m, h i y = 0 := by
  obtain ⟨C,O,m,hp,_,hb,w⟩ := r
  refine ⟨m,?_⟩
  filter_upwards [O.isOpen.mem_nhds hp] with y hy
  exact AllDegrees.vanish w hb hy

theorem Calculates.step (r : Calculates D c h p) (n : ℕ) :
    alternating h n p + alternating h (n+1) p = (h n p : ℤ) := by
  obtain ⟨m,w⟩ := r.bound
  exact alternating_step w.self_of_nhds n
end Oka.Grauert.Perfect
