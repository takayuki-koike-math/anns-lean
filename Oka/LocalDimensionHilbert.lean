module

public import Oka.LocalDimensionStalkDimensions
public import Oka.HilbertSamuelDegree

/-! Hilbert--Samuel dimension and multiplicity at a stalk of a coherent module on a general complex space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension StalkRing RegularSequence IdealFamily HilbertSamuel LocalRank ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}
variable {P Q : IdealFamily.Ideals R} {c : ℂ →+* Coeff R ⊤}
variable (T : Thickening R A) (a : Atlas A) (c : ℂ →+* Coeff R ⊤) (hc : (T.map ⊤).comp c = a.scalars)

def lengths (M : SheafOfModules.{0} R) (x : X) (n : ℕ) := lengthAt T c M x (n+1)

include hc in
theorem hilbert_stalk (m : Coherent R M) (x : X) :
    HilbertSamuel.dimension (lengths T c M x) = stalkDim T c M x ∧
      (0 < HilbertSamuel.multiplicity (lengths T c M x) ↔ x ∈ moduleSupport M) := by
  let _ := StalkRing.ring T x
  let _ := StalkRing.isLocal T a x
  let _ := StalkRing.noetherian T a x
  let _ := Module.compHom (stalk R x) (StalkModule.constants c x)
  let _ := scalarTower T c x
  let _ := StalkModule.structureAt c M x
  let _ := StalkModule.tower c M x
  let _ : Module.Finite (stalk R x) (G c M x) := StalkModule.finite c M x m.1
  have h : FiniteBlocks (maximal T x) (stalk R x) :=
    ring_blocks (fun n => ring_finite T c x a hc n)
  have t : FiniteBlocks (maximal T x) (G c M x) :=
    fun n => jet_finite T c M x a hc m.1 (n+1)
  have l : lengths T c M x = numbers (maximal T x) (G c M x) := rfl
  rw [l]
  rw [StalkRing.maximal_eq T a x] at h t ⊢
  refine ⟨HilbertSamuel.dimension_eq h t,?_⟩
  rw [multiplicity_pos_iff t (IsLocalRing.maximalIdeal.isMaximal _).ne_top,
    ← Module.supportDim_ne_bot_iff_nontrivial (stalk R x) (G c M x)]
  exact stalkDim_ne_bot T c a m

include hc in
theorem hilbert_dimension (m : Coherent R M) (x : X) :
    HilbertSamuel.dimension (lengths T c M x) = localDim A (moduleSupport M) x :=
  (hilbert_stalk T a c hc m x).1.trans (stalkDim_eq T c a m x)
end Oka.Grauert.LocalDimension
