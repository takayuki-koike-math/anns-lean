module

public import Oka.IdealBaseGlobal

/-! Finite adic cuts realize the prescribed quotient on the base and on the source. -/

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
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}

theorem finite_presentation (L : SheafOfModules.{0} S) (l : List (Coeff S ⊤)) (D : Thickening S B) :
    Presents c (fun y => germIdeal y l) (Adic.π D L l) := by
  refine ⟨inferInstance,fun y x => ?_⟩
  let _ := StalkRing.ring D y
  let _ := structureAt c L y
  rw [← LinearMap.mem_ker,← Adic.kernel_out]
  exact (mem_germIdeal c L y D l x).symm

theorem finite_pulled (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :
    Presents d (pulled u (fun y => germIdeal y l)) (out u M l) := by
  rw [show pulled u (fun y => germIdeal y l) = _ from funext (pulled_list u l)]
  exact finite_presentation d M _ T

theorem Kills.through_list (v : L ⟶ N') (h : Kills c (fun y => germIdeal y l) v) :
    ∃ w : Adic.cut D L l ⟶ N', Adic.π D L l ≫ w = v := by
  apply Adic.lift
  intro z hz
  apply IdealFamily.zero c
  intro y x
  rw [ComplexStalk.comp]
  apply h
  exact ((finite_presentation c L l D).2 _ _).mp
    (zero_morph c (Adic.π_kills D L hz) x)

theorem Kills.through (h : Kills d (pulled u P) v) (j : ∀ y, germIdeal y l ≤ P y) :
    ∃ w : Adic.Q u M l ⟶ N, out u M l ≫ w = v := by
  apply Kills.through_list d v
  intro x z hz
  apply h
  apply part_mono d M x (P := fun y => germIdeal y (l.map (pull u.σ ⊤))) _ hz
  rw [← pulled_list]
  exact Ideal.map_mono (j _)
end Oka.Grauert.IdealFamily
