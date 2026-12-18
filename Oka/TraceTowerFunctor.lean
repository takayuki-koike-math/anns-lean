module

public import Oka.TraceTowerMaps

/-! The inverse limit and the canonical homomorphism into it are natural. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceIdeal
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
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}

variable (v : M ⟶ N) (w : N ⟶ F) (l : Local P) (k : Local Q) (t : Local Z)
variable (e : P ≤ Q) (r : Q ≤ Z)

def map (e : P ≤ Q) :
    threads u q p d M l →ₗ[StalkRing.stalk S p] threads u q p d N k where
  toFun x := ⟨fun n => mapLevel u q p d v k e n (x.val n), by
    intro n m h
    exact (map_down u q p d v k e l h (x.val m)).trans
      (congrArg (mapLevel u q p d v k e n) (x.property h))⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (mapLevel u q p d v k e n) _ _)
  map_smul' z x := Subtype.ext (funext fun n => map_smul (mapLevel u q p d v k e n) z _)

theorem ev_map (n : ℕ) (x : threads u q p d M l) :
    ev u q p d N k n (map u q p d v l k e x) =
      mapLevel u q p d v k e n (ev u q p d M l n x) := rfl

theorem map_into (x : H u.σ p M q) :
    map u q p d v l k e (into u q p d M l x) = into u q p d N k (induced u.σ p q v x) :=
  ext u q p d N k (fun n => map_send u q p d v k e n x)

theorem map_id (x : threads u q p d M l) :
    map u q p d (𝟙 M) l l le_rfl x = x := by
  apply ext u q p d M l
  intro n
  rw [ev_map]
  unfold mapLevel arrow
  rw [identity,induced_id]

theorem map_comp (x : threads u q p d M l) :
    map u q p d w k t r (map u q p d v l k e x) =
      map u q p d (v ≫ w) l t (e.trans r) x := by
  apply ext u q p d F t
  intro n
  rw [ev_map,ev_map,ev_map]
  unfold mapLevel arrow
  rw [← induced_comp,comp]
end Oka.Grauert.TraceTower
