module

public import Oka.SplitExtensionSheaf

/-! On a chart with reduction kernel killed by its nth power, twice that exponent kills the kernel of a split square-zero extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U V P Q : Opens X} {x : X} {I : Type}

abbrev reduction := quotient T M ≫ T.π

theorem cut_fst (i : V ≤ U) (s : Pair T M U) : (cut T M i s).fst = ρ R i s.fst := rfl

theorem cut_nil (i : V ≤ U) (s : Sec M U) :
    cut T M i (nil T M U s) = nil T M V (rst M i s) :=
  Pair.ext (map_zero _) rfl

theorem cut_incl (i : V ≤ U) (a : Coeff R U) :
    cut T M i (incl T M U a) = incl T M V (ρ R i a) :=
  Pair.ext rfl (rst_zero M i)

theorem kills_second {n : ℕ} (a b : Pair T M U) (ha : Kills T.π n a.fst) (hb : b.fst = 0) :
    Kills (reduction T M) n (U := U) (a * b) := by
  induction n generalizing U with
  | zero => exact Pair.square a b ha hb
  | succ n ih =>
    intro V i t ht
    let c : Pair T M V := t
    change Kills (reduction T M) n (U := V) (cut T M i (a*b)*c)
    rw [map_mul,mul_right_comm]
    exact ih _ _ (ha V i c.fst ht) ((congrArg (ρ R i) hb).trans (map_zero _))

theorem kills_both {m n : ℕ} (a : Pair T M U)
    (hm : Kills T.π m (1 : Coeff R U)) (ha : Kills T.π n a.fst) :
    Kills (reduction T M) (m+n) (U := U) a := by
  induction n generalizing U with
  | zero =>
    have d := kills_second T M (1 : Pair T M U) a hm ha
    rw [one_mul] at d
    exact d
  | succ n ih =>
    intro V i t ht
    let c : Pair T M V := t
    have w := T.kills_res hm i
    rw [map_one] at w
    exact ih (cut T M i a * c) w (ha V i c.fst ht)

theorem nilpotent (x : X) :
    ∃ (U : Opens X), x ∈ U ∧ ∃ n, Kills (reduction T M) n (1 : Coeff (sheaf T M) U) := by
  obtain ⟨U,h,n,w⟩ := T.nil x
  exact ⟨U,h,n+n,kills_both T M (1 : Pair T M U) w w⟩
end Oka.Grauert.SplitExtension
