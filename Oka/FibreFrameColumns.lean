module

public import Oka.TopFibreQuotientSupport

/-! Coordinate map on a closed fibre and its description through residues of the normalized global Leray sections wherever base change holds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank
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
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable [T2Space X] [T2Space Y] (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M)
variable (e : Function.Bijective (FlatFamily.beta u M c a b q p))
variable {I : Type} [Fintype I]

def residue :
    space D c (Parameter.image u M q) p ≃ₗ[ℂ] ↥(TraceBase.H u q c p d M) :=
  (LinearEquiv.ofBijective _ e).trans (TraceBase.closed u q c p d a b hf)

abbrev sections (x : I → (under M).H q) (i : I) :=
  LerayBoundary.edge u.σ M q (x i)

abbrev atPoint (x : I → (under M).H q) : I → G c (Parameter.image u M q) p :=
  fun i => TraceRestriction.atPoint u.σ c p M q (x i)

abbrev values (x : I → (under M).H q) : I → ↥(TraceBase.H u q c p d M) :=
  fun i => FibreInterpolation.closed u q p d M (x i)

abbrev evaluate (x : I → (under M).H q) :=
  Fintype.linearCombination ℂ (values u q c p d x)

omit [Fintype I] in
theorem project_value (x : I → (under M).H q) (i : I) :
    residue u q c p d a b hf e
      (project D c (Parameter.image u M q) p (atPoint u q c p x i)) =
    values u q c p d x i :=
  FibreInterpolation.beta u q c p d a b hf (x i)

theorem combination (x : I → (under M).H q) (z : I → ℂ) :
    residue u q c p d a b hf e
      (columns D c (Parameter.image u M q) p (atPoint u q c p x) z) =
    evaluate u q c p d x z := by
  rw [columns,evaluate,Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (map_smul _ _ _).trans (congrArg (fun v => z i • v) (project_value u q c p d a b hf e x i))

theorem factor (x : I → (under M).H q) :
    ⇑(evaluate u q c p d x) = ⇑(residue u q c p d a b hf e) ∘
      ⇑(columns D c (Parameter.image u M q) p (atPoint u q c p x)) :=
  funext fun z => (combination u q c p d a b hf e x z).symm
end Oka.Grauert.FibreFrame
