module

public import Oka.TraceReductionShort

/-! Morphisms of reduced rows for all pairs of powers, commuting with the projections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily RegularSequence StalkModule StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact) (l : Local P) (x : X)

variable {m n : ℕ} (e : n ≤ m)

theorem arrow_down (v : M ⟶ N) :
    TraceTower.transition u d M l e ≫ arrow u d (l.pow D n) v =
      arrow u d (l.pow D m) v ≫ TraceTower.transition u d N l e := by
  unfold TraceTower.transition arrow
  rw [TraceTower.comp,TraceTower.comp,Category.id_comp,Category.comp_id]

def down (C : ShortComplex (SheafOfModules.{0} R)) :
    row u d (l.pow D m) C ⟶ row u d (l.pow D n) C :=
  ShortComplex.homMk (TraceTower.transition u d C.X₁ l e) (TraceTower.transition u d C.X₂ l e)
    (TraceTower.transition u d C.X₃ l e) (arrow_down u d l e C.f) (arrow_down u d l e C.g)

theorem proj_down (C : ShortComplex (SheafOfModules.{0} R)) :
    project u d (l.pow D m) C ≫ down u d l e C = project u d (l.pow D n) C := by
  apply ShortComplex.Hom.ext
  · exact TraceTower.project u d C.X₁ l e
  · exact TraceTower.project u d C.X₂ l e
  · exact TraceTower.project u d C.X₃ l e
end Oka.Grauert.TraceReduction
