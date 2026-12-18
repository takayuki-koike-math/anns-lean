module

public import Oka.IdealSubspacePreimage

/-! Naturality of local base change simultaneously in the module and the ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) 
variable {K : Ideal (Coeff S ⊤)}
variable [T2Space Y]

variable {M' N' : SheafOfModules.{0} R}
variable {v : M ⟶ M'} {w : N ⟶ N'}

theorem comparison_natural (b : Atlas B) (l : Local P) (r : Local Q) (i : P ≤ Q)
    (ft : (Parameter.image u N q).IsFiniteType)
    (h : Kills d (pulled u P) v) (k : Kills d (pulled u Q) w)
    (s : M ⟶ N) (t : M' ⟶ N') (e : s ≫ w = v ≫ t) :
    IdealFamily.change D c (higher u q s) ft r i ≫ comparison u q c d b r k =
      comparison u q c d b l h ≫ higher u q t := by
  rw [← cancel_epi (proj c P (Parameter.image u M q)),change_comm_assoc,comparison_comm,
    comparison_comm_assoc,higher,higher,higher,higher,← Functor.map_comp,
    ← Functor.map_comp,e]

theorem comparison_proj (b : Atlas B) (l : Local P) (r : Local Q) (i : P ≤ Q)
    (ft : (Parameter.image u N q).IsFiniteType)
    (hM : M.IsFiniteType) (hN : N.IsFiniteType) (s : M ⟶ N) :
    IdealFamily.change D c (higher u q s) ft r i ≫
      comparison u q c d b r (((r.pulled u).presents T d hN).kills d) =
    comparison u q c d b l (((l.pulled u).presents T d hM).kills d) ≫
      higher u q (IdealFamily.change T d s hN (r.pulled u) (pulled_mono u i)) :=
  comparison_natural u q c d b l r i ft _ _ s _
    (change_comm T d s hN (r.pulled u) (pulled_mono u i)).symm

theorem comparison_global (b : Atlas B) (l : Local P) (k : Global P)
    (h : Kills d (pulled u P) v) :
    comparison u q c d b l h = IdealFamily.compare u q c d b k h := by
  rw [← cancel_epi (proj c P (Parameter.image u M q)),comparison_comm,compare_comm]
end Oka.Grauert.IdealFamily
