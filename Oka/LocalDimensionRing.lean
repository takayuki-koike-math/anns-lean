module

public import Oka.LocalDimensionFinite
public import Oka.FibreDimensionLocalRing
public import Oka.IdealFamilySum
public import Oka.AnnihilatorLocal
public import Oka.AnnihilatorSupport

/-! Local dimension of zero sets and coherent supports computed in the full, possibly nonreduced local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension StalkRing RegularSequence IdealFamily Normalize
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

variable (T : Thickening R A)

theorem along_comap (E : Set X) (x : X) :
    (vanishing A E x).comap (StalkRing.reduce T x) = Components.along T E x := by
  rw [vanishing_along]
  ext s
  obtain ⟨U,_,hx,t,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens X) from trivial)
  rw [Ideal.mem_comap,reduce_germ,Components.along_iff,Components.along_iff]
  rfl

theorem along_dim (E : Set X) (x : X) :
    let _ := StalkRing.ring T x
    localDim A E x = ringKrullDim (stalk R x ⧸ Components.along T E x) := by
  let _ := StalkRing.ring T x
  obtain ⟨w⟩ := AnalyticSpace.FibreDimension.quotient_onto
    (StalkRing.reduce T x) (reduce_onto T x) (vanishing A E x)
  rw [← along_comap T E x]
  exact ringKrullDim_eq_of_ringEquiv w.symm

theorem ideal_dim (a : Atlas A) (h : IdealFamily.Local P) (x : X) :
    let _ := StalkRing.ring T x
    localDim A (zeros P) x = ringKrullDim (stalk R x ⧸ P x) := by
  let _ := StalkRing.ring T x
  rw [along_dim T,← h.radical_eq T a]
  exact quotient_radical (P x)

theorem support_dim (a : Atlas A) (c : ℂ →+* Coeff R ⊤) (m : Coherent R M) (x : X) :
    let _ := StalkRing.ring T x
    localDim A (moduleSupport M) x =
      ringKrullDim (stalk R x ⧸ StalkAnnihilator.atPoint c M x) := by
  let _ := StalkRing.ring T x
  rw [← StalkAnnihilator.support c m.1]
  exact ideal_dim T a (StalkAnnihilator.equations T c m) x
end Oka.Grauert.LocalDimension
