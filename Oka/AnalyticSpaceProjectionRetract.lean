module

public import Oka.AnalyticSpaceProjectionAdditive

/-! The projection formula for coefficients which are direct summands of a finite free module. No properness assumptions are needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {N N' : SheafOfModules.{0} Y.R} {M : SheafOfModules.{0} X.R} (q : ℕ)

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {F H : C ⥤ D} [F.Additive] [H.Additive] (η : F ⟶ H) {A J : C}
variable {ι : Type*} [Fintype ι] (a : ι → (J ⟶ A)) (i : ι → (A ⟶ J))

theorem iso_of_retract (d : ∑ t, a t ≫ i t = 𝟙 J) [IsIso (η.app A)] :
    IsIso (η.app J) := by
  refine ⟨∑ t, H.map (a t) ≫ inv (η.app A) ≫ F.map (i t),?_,?_⟩
  · rw [Preadditive.comp_sum,← F.map_id,← d,F.map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Category.assoc,← η.naturality,Category.assoc,IsIso.hom_inv_id_assoc,F.map_comp]
  · rw [Preadditive.sum_comp,← H.map_id,← d,H.map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Category.assoc,Category.assoc,η.naturality,IsIso.inv_hom_id_assoc,H.map_comp]
end

def FiniteSummand {Y : AnalyticSpace} (N : SheafOfModules.{0} Y.R) : Prop :=
  ∃ (r : ℕ) (a : Fin r → (N ⟶ SheafOfModules.unit Y.R))
    (i : Fin r → (SheafOfModules.unit Y.R ⟶ N)), ∑ t, a t ≫ i t = 𝟙 N

theorem summand (h : FiniteSummand (Y := Y) N) : IsIso (arrow f N M q) := by
  obtain ⟨r,a,i,d⟩ := h
  let η := transformation f M q
  let _ := additive ((image f q).obj M)
  let _ := target_additive f M q
  let _ : IsIso (η.app (SheafOfModules.unit Y.R)) := unit q f M
  exact iso_of_retract η a i d
end Projection
end Oka.Grauert.AnalyticSpace
