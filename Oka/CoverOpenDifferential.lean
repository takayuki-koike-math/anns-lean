module

public import Oka.CoverOpenRestrictions

/-! The alternating Čech differential commutes with restriction, also for the augmented part of the recursion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω : I → Opens X} {l : List I} {a : I} {n : ℕ}
variable {L H : Opens X} {V W : Opens L} {P Q : Opens X}

theorem narrow_δ (i : Open.up L V ≤ P) (x : Co M Ω P l n) :
    δ (narrowTo i x) = narrowTo i (δ x) := by
  induction l generalizing n V P with
  | nil => exact empty_ext _ _
  | cons a l ih =>
    let j := (piece_inf L V (Ω a)).le.trans (inf_le_inf i le_rfl)
    cases n with
    | zero =>
      apply pair_ext
      · rw [fst_δ₀,fst_narrow,fst_δ₀,← ih]
        exact congrArg δ (Cech.at_zero _ _ rfl)
      · rw [snd_δ₀,snd_narrow,snd_δ₀]
        apply Cech.at_zero
        exact (rst_rst M (up_mono L (inf_le_left (b := down L (Ω a)))) i (x .nil)).trans
          (rst_rst M j inf_le_left (x .nil)).symm
    | succ n =>
      apply pair_ext
      · rw [fst_δ,fst_narrow,fst_narrow,fst_δ,ih]
      · rw [snd_δ,fst_narrow,snd_narrow,snd_narrow,snd_δ,narrow_sub,ih,
          narrow_natural i j inf_le_left inf_le_left]
end Oka.Grauert.Perfect
