module

public import Oka.LerayFiniteness

/-! A sharp simultaneous vanishing bound for the positive cohomology of all sheaves with the prescribed support. -/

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
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)

open CohomologicalDimension

variable (d : (exceptional f (moduleSupport M)).Finite)

def maximum (a : Atlas A) (hf : ProperSupport f M)
    (d : (exceptional f (moduleSupport M)).Finite) :=
  d.toFinset.sup (fun p => relative M p a hf)

include u a b hf hM d

omit u [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem maximum_le (g : Map A B f) (T : Thickening R A) :
    maximum a hf d ≤ q ↔ ∀ p : Y, relative M p a hf ≤ q := by
  rw [maximum,Finset.sup_le_iff]
  constructor
  · intro h p
    by_cases e : (moduleSupport M ∩ Fiber f p).Finite
    · rw [(relative_zero M p a b hf g T hM).mpr e]
      exact Nat.zero_le _
    exact h p (d.mem_toFinset.mpr e)
  · exact fun h p _ => h p

include H

theorem optimal :
    BoundedBy R (moduleSupport M) q ↔ maximum a hf d ≤ q :=
  (dimension_iff q u a b H hf).trans (maximum_le q a b hf hM d g T).symm

theorem optimal_attained (h : 0 < maximum a hf d) :
    ∃ p : Y, p ∈ exceptional f (moduleSupport M) ∧ relative M p a hf = maximum a hf d ∧
      ∃ L : SheafOfModules.{0} R, moduleSupport L ⊆ moduleSupport M ∩ Fiber f p ∧
        Coherent R L ∧ Nontrivial ((under L).H (maximum a hf d)) := by
  have hp : ¬∀ p : Y, relative M p a hf ≤ maximum a hf d - 1 :=
    fun e => (Nat.sub_lt h Nat.one_pos).not_ge ((maximum_le _ a b hf hM d g T).mpr e)
  push Not at hp
  obtain ⟨p,hp⟩ := hp
  have h1 := (maximum_le (maximum a hf d) a b hf hM d g T).mp le_rfl p
  have he : relative M p a hf = maximum a hf d := by omega
  have hin : (moduleSupport M ∩ Fiber f p).Infinite := fun t =>
    h.ne' (he.symm.trans ((relative_zero M p a b hf g T hM).mpr t))
  refine ⟨p,hin,he,?_⟩
  rw [← he]
  exact attained u a b H hf p hin.nonempty
end Oka.Grauert.Leray
