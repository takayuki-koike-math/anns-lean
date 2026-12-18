module

public import Oka.FibreInterpolationClosed

/-! Exact pointwise description of the image on a product of closed fibres over a Stein base. Flatness is unnecessary. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower RegularSequence TraceInterpolation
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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)
variable (hr : Coherent S (SheafOfModules.unit S)) (k : ∀ y ∈ E, FlatAlong u M y d)

def family (M : SheafOfModules.{0} R) (E : Set Y) :
    (under M).H q →+ (∀ y : E, target f y.val (closedCoefficients u d {y.val} M) q) where
  toFun x y := closed u q y.val d M x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

include c a b hs hf hM r

theorem image (w : ∀ y : E, target f y.val (closedCoefficients u d {y.val} M) q) :
    (∃ x, family u q d M E x = w) ↔ ∀ y : E, ∃ v, TraceChange.specialize u q y.val d M v = w y := by
  constructor
  · rintro ⟨x,rfl⟩ y
    exact ⟨value f q y.val M x,rfl⟩
  intro h
  choose v hv using h
  obtain ⟨x,hx⟩ := simultaneous u q c d a b hs hf hM r (fun y => TraceFormal.pointIdeal D y.val)
    (fun y => at_point D y.val) (fun y => TraceFormal.point_local D b y.val) (fun _ => 1) v
  refine ⟨x,funext fun y => ?_⟩
  exact (first_jet u q c y.val d x).symm.trans
    ((congrArg (first u q c y.val d M) (hx y 1 le_rfl)).trans
      ((first_send u q c y.val d (v y)).trans (hv y)))

theorem onto :
    Function.Surjective (family u q d M E) ↔ ∀ y ∈ E, TraceChange.Good u q y d M := by
  constructor
  · intro h y hy v
    let w : ∀ z : E, target f z.val (closedCoefficients u d {z.val} M) q :=
      Function.update 0 (⟨y,hy⟩ : E) v
    obtain ⟨x,hx⟩ := h w
    exact ⟨value f q y M x,(congrFun hx ⟨y,hy⟩).trans (Function.update_self ..)⟩
  exact fun h w => (image u q c d a b hs hf hM r w).mpr fun y => h y.val y.property (w y)
end Oka.Grauert.FibreInterpolation
