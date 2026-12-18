module

public import Oka.IdealMapsChange

/-! Naturality of the comparison for any square of coefficient morphisms above a pair of nested ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {M' : SheafOfModules.{0} R} {v : M ⟶ M'}

theorem pulled_mono (i : P ≤ Q) : pulled u P ≤ pulled u Q :=
  fun _ => Ideal.map_mono (i _)

variable {N' : SheafOfModules.{0} R}

theorem natural (b : Atlas B) (k : Global P) (r : Global Q) (i : P ≤ Q)
    (hQ : Local Q) (ft : (Parameter.image u N q).IsFiniteType)
    {w : N ⟶ N'} (h : Kills d (pulled u P) v) (l : Kills d (pulled u Q) w)
    (s : M ⟶ N) (t : M' ⟶ N') (e : s ≫ w = v ≫ t) :
    change D c (higher u q s) ft hQ i ≫ compare u q c d b r l =
      compare u q c d b k h ≫ higher u q t := by
  rw [← cancel_epi (proj c P (Parameter.image u M q)),change_comm_assoc,compare_comm,
    compare_comm_assoc,higher,higher,higher,higher,← Functor.map_comp,
    ← Functor.map_comp,e]

theorem natural_proj (b : Atlas B) (k : Global P) (r : Global Q) (i : P ≤ Q)
    (hP : Local P) (hQ : Local Q) (ft : (Parameter.image u N q).IsFiniteType)
    (hM : M.IsFiniteType) (hN : N.IsFiniteType) (s : M ⟶ N) :
    change D c (higher u q s) ft hQ i ≫
      compare u q c d b r (((hQ.pulled u).presents T d hN).kills d) =
    compare u q c d b k (((hP.pulled u).presents T d hM).kills d) ≫
      higher u q (change T d s hN (hQ.pulled u) (pulled_mono u i)) :=
  IdealFamily.natural u q c d b k r i hQ ft _ _ s _
    (change_comm T d s hN (hQ.pulled u) (pulled_mono u i)).symm
end Oka.Grauert.IdealFamily
