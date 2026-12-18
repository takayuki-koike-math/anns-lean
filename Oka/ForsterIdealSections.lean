module

public import Oka.ForsterLiftPrescribed

/-! Converting ideal-valued sections to global functions, and pointwise generation to a nonvanishing condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

open _root_.Oka.Grauert.Nullstellensatz First StalkRing

theorem unit_part (P : ClosedIdeal X) (x : X) :
    IdealFamily.part X.scalars P.ideal (First.unit X) x ≤
      IdealFamily.asPart X.scalars P.ideal x := by
  let _ := StalkModule.structureAt X.scalars (First.unit X) x
  let e := unitEquiv X.scalars x
  apply Submodule.smul_le.mpr
  intro r hr y _
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [← map_smul]
  exact (IdealFamily.mem_part _ _).mpr (Ideal.mul_mem_right z _ hr)

theorem embed_mem (P : ClosedIdeal X) (s : Sec (sub P (First.unit X)) ⊤) :
    (action (embed P (First.unit X)) ⊤ s : Coeff X.R ⊤) ∈ IdealFamily.sections P.ideal := by
  apply (IdealFamily.mem_sections _).mpr
  intro x
  apply (IdealFamily.mem_part X.scalars _).mp
  apply unit_part
  change unitMap X.scalars x (StalkRing.germ X.R (show x ∈ (⊤ : Opens X) from trivial)
    (action (embed P (First.unit X)) ⊤ s)) ∈ _
  rw [unitMap_germ,← morph_germ]
  exact JetInterpolation.into_condition X.scalars _ _

omit [Fintype I] in
theorem unit_not_zero (s : I → Coeff X.R ⊤) (h : SpansAt (M := First.unit X) s x) :
    x ∉ zeroSet X.T s := by
  let _ := StalkModule.structureAt X.scalars (First.unit X) x
  let e := unitEquiv X.scalars x
  let f := e.symm.toLinearMap
  have eq (i : I) : f (germs X.scalars (M := First.unit X) s
      (show x ∈ (⊤ : Opens X) from trivial) i) = global X.R x (s i) := by
    change e.symm (ComplexStalk.germ X.scalars _ _ _) = _
    rw [← unitMap_germ]
    exact e.symm_apply_apply _
  intro z
  have l : Uniformity.familyAt X.scalars (M := First.unit X) s
      (show x ∈ (⊤ : Opens X) from trivial) ≤ Submodule.comap f (maximal X.T x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change f (germs X.scalars (M := First.unit X) s (show x ∈ (⊤ : Opens X) from trivial) j) ∈ maximal X.T x
    rw [eq,mem_maximal,eval_global]
    exact z j
  have a : e 1 ∈ Uniformity.familyAt X.scalars (M := First.unit X) s
      (show x ∈ (⊤ : Opens X) from trivial) := by
    rw [show Uniformity.familyAt X.scalars (M := First.unit X) s
      (show x ∈ (⊤ : Opens X) from trivial) = ⊤ from h]
    exact Submodule.mem_top
  have b : e.symm (e 1) ∈ maximal X.T x := l a
  rw [e.symm_apply_apply,mem_maximal,map_one] at b
  exact one_ne_zero b
end Oka.Grauert.Forster
