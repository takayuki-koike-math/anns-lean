module

public import Oka.ParameterSequence
public import Oka.ParameterSupport

/-! Regularity, support and the comparison criterion for every positive infinitesimal order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable (M) (z : Coeff S ⊤) (q : ℕ)


theorem times_one (D : Thickening S B) (L : SheafOfModules.{0} S) :
    times D L 1 = 𝟙 _ := by
  ext V x
  change ρ S (le_top (a := V.unop)) 1 • (show Sec L V.unop from x) = _
  rw [map_one,one_smul]
  rfl

theorem times_mul (D : Thickening S B) (L : SheafOfModules.{0} S) (s t : Coeff S ⊤) :
    times D L (s*t) = times D L s ≫ times D L t := by
  ext V x
  change ρ S (le_top (a := V.unop)) (s*t) • (show Sec L V.unop from x) =
    ρ S (le_top (a := V.unop)) t • (ρ S (le_top (a := V.unop)) s • x)
  rw [map_mul,D.comm, mul_smul]

theorem times_power (D : Thickening S B) (L : SheafOfModules.{0} S)
    (s : Coeff S ⊤) (e : Mono (times D L s)) (n : ℕ) : Mono (times D L (s^n)) := by
  induction n with
  | zero => rw [pow_zero,times_one]; infer_instance
  | succ n ih => rw [pow_succ,times_mul]; infer_instance

theorem power_iff (D : Thickening S B) (L : SheafOfModules.{0} S)
    (s : Coeff S ⊤) (n : ℕ) : Mono (times D L (s^(n+1))) ↔ Mono (times D L s) := by
  refine ⟨fun e => ?_,fun h => times_power D L s h _⟩
  rw [pow_succ',times_mul] at e
  exact mono_of_mono _ (times D L (s^n))

theorem ZeroOnlyAt.power {z : Coeff S ⊤} (hp : ZeroOnlyAt D z p) (n : ℕ) :
    ZeroOnlyAt D (z^n) p := by
  intro y hy
  apply hp
  change B.ev ⟨y,show y ∈ (⊤ : Opens Y) from trivial⟩ (D.map ⊤ (z^n)) = 0 at hy
  rw [map_pow,map_pow] at hy
  exact eq_zero_of_pow_eq_zero hy

theorem regular_power (h : Regular u M z) (n : ℕ) : Regular u M (z^n) := by
  unfold Regular
  rw [map_pow]
  exact times_power _ _ _ h n

theorem comparison_power (h : Regular u M z) (n : ℕ) :
    IsIso (comparison u M (z^(n+1)) q) ↔ IsIso (comparison u M z q) :=
  (comparison_iff _ _ _ q (regular_power u M z h _)).trans
    ((power_iff D (image u M (q+1)) z n).trans (comparison_iff _ _ _ q h).symm)

end Oka.Grauert.Parameter
