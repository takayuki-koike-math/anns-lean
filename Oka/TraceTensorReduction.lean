module

public import Oka.TraceTensorFlat
public import Oka.TraceChangeModule

/-! Ideal reduction at all points of a fibre, and the corresponding quotient criterion on cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily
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
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} {v : M ⟶ N}
variable (x : Fiber f p)

theorem reduce_point (t : Presents d (IdealFamily.pulled u P) v) :
    let _ := StalkRing.ring D p
    FibreTensor.QuotientAt (atPoint u.σ p D d M x) (P p) (traceMap f p v) := by
  let _ := StalkRing.ring D p
  have := t.1
  constructor
  · intro z
    obtain ⟨y,rfl⟩ := (stalk (Fiber f p) d N x).surjective z
    obtain ⟨y,rfl⟩ := ComplexStalk.onto d x.val v y
    exact ⟨_,stalk_natural _ d x v y⟩
  · intro z
    change AbPoint.map x (traceMap f p v) (stalk (Fiber f p) d M x z) = 0 ↔ _
    unfold traceMap
    rw [stalk_natural,map_eq_zero_iff _ (stalk (Fiber f p) d N x).injective,t.2]
    exact member u p d x P z

theorem reduction (t : Presents d (IdealFamily.pulled u P) v) :
    let _ := StalkRing.ring D p
    FibreTensor.Reduction (action u.σ p D d M q) (P p) (traceMap f p v) :=
  fun x => reduce_point u p d x t

theorem on_cohomology (I : Ideal (StalkRing.stalk S p))
    (t : TraceChange.Reduces u.σ p q I v) :
    let _ := StalkRing.ring D p
    FibreTensor.QuotientAt (action u.σ p D d M q).coh I (traceMap f p v) := by
  let _ := StalkRing.ring D p
  refine ⟨t.1,?_⟩
  intro z
  change z ∈ LinearMap.ker (TraceTower.induced u.σ p q v) ↔ _
  exact Iff.of_eq (congrArg (fun L => z ∈ L) t.2)
end Oka.Grauert.TraceTensor
