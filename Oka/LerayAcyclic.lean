module

public import Oka.LerayRows

/-! Acyclicity of cycles and boundaries from acyclicity of all the cohomology sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R} (J : InjectiveResolution M) (q : ℕ)

def Acyclic (L : SheafOfModules.{0} S) : Prop :=
  ∀ n : ℕ, Subsingleton ((under L).H (n+1))

def Good : Prop :=
  Acyclic (push σ M) ∧ ∀ i : ℕ, Acyclic (Cech.H σ J i)

theorem acyclic_quotient {C : ShortComplex (SheafOfModules.{0} S)} (h : C.ShortExact)
    (ha : Acyclic C.X₁) (hb : Acyclic C.X₂) : Acyclic C.X₃ := by
  intro n
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := Sheaf.H.longSequence_exact₃ (under_exact h) x rfl ((ha (n+1)).elim _ _)
  obtain ⟨b,rfl⟩ := Sheaf.H.longSequence_exact₃ (under_exact h) y rfl ((ha (n+1)).elim _ _)
  rw [(hb n).elim a b]

theorem acyclic_middle {C : ShortComplex (SheafOfModules.{0} S)} (h : C.ShortExact)
    (ha : Acyclic C.X₁) (hc : Acyclic C.X₃) : Acyclic C.X₂ := by
  intro n
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := Sheaf.H.longSequence_exact₂ (under_exact h) x ((hc n).elim _ _)
  obtain ⟨b,rfl⟩ := Sheaf.H.longSequence_exact₂ (under_exact h) y ((hc n).elim _ _)
  rw [(ha n).elim a b]

theorem terms_acyclic : Acyclic (terms σ J q) :=
  fun n => flasque_acyclic n (push_flasque f (Grauert.flasque (term J q)))

theorem cycles_acyclic (h : Good σ J) : Acyclic (cycles σ J q) := by
  induction q with
  | zero => exact h.1
  | succ n ih =>
    exact acyclic_middle (second_exact σ J n)
      (acyclic_quotient (first_exact σ J n) ih (terms_acyclic σ J n)) (h.2 (n+1))

theorem boundaries_acyclic (h : Good σ J) : Acyclic (boundaries σ J q) :=
  acyclic_quotient (first_exact σ J q) (cycles_acyclic σ J q h) (terms_acyclic σ J q)

theorem lift_boundary (h : Good σ J) : Function.Surjective (action (toBoundary σ J q) ⊤) :=
  lift_of_vanish (under_exact (first_exact σ J q)) (cycles_acyclic σ J q h 0)

theorem lift_class (h : Good σ J) : Function.Surjective (action (Cech.π σ J (q+1)) ⊤) :=
  lift_of_vanish (under_exact (second_exact σ J q)) (boundaries_acyclic σ J q h 0)
end Oka.Grauert.Leray
