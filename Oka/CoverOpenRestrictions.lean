module

public import Oka.CoverOpenIntersections

/-! Restriction to the open subspace is natural, additive, and semilinear on cochains. -/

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

variable (i : Open.up L V ≤ P)

theorem narrow_natural (j : Open.up L W ≤ Q) (k : W ≤ V) (m : Q ≤ P) (x : Co M Ω P l n) :
    res le_rfl k (narrowTo i x) = narrowTo j (res le_rfl m x) := by
  funext t
  exact (rst_rst M (up_mono L (Cech.mono le_rfl k t)) (piece_le i Ω t) (x t)).trans
    (rst_rst M (piece_le j Ω t) (Cech.mono le_rfl m t) (x t)).symm

theorem narrow_add (x y : Co M Ω P l n) :
    narrowTo i (x+y) = narrowTo i x + narrowTo i y :=
  funext fun t => rst_add M (piece_le i Ω t) (x t) (y t)

theorem narrow_sub (x y : Co M Ω P l n) :
    narrowTo i (x-y) = narrowTo i x - narrowTo i y :=
  funext fun _ => map_sub _ _ _

theorem narrow_mul (z : Coeff R P) (x : Co M Ω P l n) :
    narrowTo i (Cech.mul z x) =
      Cech.mul (R := Open.ring L R) (M := Open.restrict L M) (ρ R i z) (narrowTo i x) := by
  funext t
  let j := area_le (Ω := pieces L Ω) (U := V) t
  let k := area_le (Ω := Ω) (U := P) t
  change rst M (piece_le i Ω t) (ρ R k z • x t) =
    ρ R (up_mono L j) (ρ R i z) • rst M (piece_le i Ω t) (x t)
  rw [rst_smul,Transfer.rr,Transfer.rr]

theorem fst_narrow (x : Co M Ω P (a::l) (n+1)) :
    Cech.fst (narrowTo i x) = narrowTo i (Cech.fst x) := rfl

theorem snd_narrow (x : Co M Ω P (a::l) (n+1)) :
    Cech.snd (narrowTo i x) =
      narrowTo ((piece_inf L V (Ω a)).le.trans (inf_le_inf i le_rfl)) (Cech.snd x) := rfl
end Oka.Grauert.Perfect
