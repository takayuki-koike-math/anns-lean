module

public import Oka.AnalyticSpaceLerayBoundary

/-! The first boundary sheaf and the short exact row of cycles for the direct image of the Godement resolution. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Horseshoe


namespace LeraySplitting
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y) (k : Y ⟶ Z)
variable (M : SheafOfModules.{0} X.R)

section
variable {C : Type*} [Category* C] [Abelian C] {A B P L : C}
variable {i : A ⟶ B} {j : B ⟶ P} {r : P ⟶ L}
variable (h : ExactPair i j) (l : ExactPair j r)

def cut : ShortComplex C := ShortComplex.mk i (kernel.lift r j l.zero) (by
  rw [← cancel_mono (kernel.ι r),Category.assoc,kernel.lift_ι,h.zero,zero_comp])

theorem cut_short [Mono i] : (cut h l).ShortExact := by
  let T := ShortComplex.mk i j h.zero
  let φ : cut h l ⟶ T := ShortComplex.homMk (𝟙 A) (𝟙 B) (kernel.ι r)
    (by change 𝟙 A ≫ i = i ≫ 𝟙 B; simp)
    (by change 𝟙 B ≫ j = kernel.lift r j l.zero ≫ kernel.ι r; simp)
  let _ : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  let _ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  let _ : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι r))
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h.exact)
    (inferInstanceAs (Mono i)) l.exact.epi_kernelLift
end

abbrev D (M : SheafOfModules.{0} X.R) := Godement.sheaf X.scalars M
abbrev Q (M : SheafOfModules.{0} X.R) := Tensor.Q M

abbrev edge : push f.lift.σ (Q M) ⟶ (image f 1).obj M :=
  boundary f (Godement.row_exact X.scalars M)

abbrev row : ShortComplex (SheafOfModules.{0} Y.R) :=
  cut (initial_exact f (Godement.row_exact X.scalars M))
    (boundary_exact f (Godement.row_exact X.scalars M))

theorem row_exact : (row f M).ShortExact := by
  let _ : PreservesLimits (direct f.lift.σ) :=
    (Ringed.adjunction f.lift.σ).rightAdjoint_preservesLimits
  let _ := (Godement.row_exact X.scalars M).mono_f
  apply cut_short

theorem flasque : TopCat.Sheaf.IsFlasque (under (row f M).X₂) where
  epi {_ _} i := (AddCommGrpCat.epi_iff_surjective _).mpr
    (Godement.extend X.scalars M (pre_le f.base i.unop.le))

theorem row_g : (row f M).g ≫ kernel.ι (edge f M) =
    (direct f.lift.σ).map (Tensor.out M) := kernel.lift_ι _ _ _
end LeraySplitting
end Oka.Grauert.AnalyticSpace
