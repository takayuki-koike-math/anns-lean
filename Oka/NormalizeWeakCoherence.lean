module

public import Oka.NormalizeWeakModule

/-! Coherence of the intrinsic weak module via a natural module isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

theorem sections_symm_res (a : Atlas A) (i : D ≤ U) (s : weakSections A U) :
    (sectionsEquiv a D).symm (weakRestrict A i s) =
      ρ (imageRing A) i ((sectionsEquiv a U).symm s) := by
  apply (sectionsEquiv a D).injective
  rw [RingEquiv.apply_symm_apply,sections_res,RingEquiv.apply_symm_apply]

theorem sections_symm_smul (a : Atlas A) (r : Coeff A.R U) (s : weakSections A U) :
    (sectionsEquiv a U).symm (weakScalar a U r * s) =
      (show Coeff (imageRing A) U from pull (projectionMap A).ringMap U r) * (sectionsEquiv a U).symm s := by
  rw [weakScalar_eq,map_mul,RingEquiv.symm_apply_apply]

def moduleEquiv (a : Atlas A) : imageModule A ≅ weakModule a where
  hom := { val := {
    app := fun D => ModuleCat.ofHom (X := (imageModule A).val.obj D)
      (Y := (weakModule a).val.obj D) {
      toFun := sectionsEquiv a D.unop
      map_add' := map_add _
      map_smul' := fun r s => map_mul (sectionsEquiv a D.unop)
        (pull (projectionMap A).ringMap D.unop r) s }
    naturality := by
      intro D E i
      ext s
      exact sections_res a i.unop.le s } }
  inv := { val := {
    app := fun D => ModuleCat.ofHom (X := (weakModule a).val.obj D)
      (Y := (imageModule A).val.obj D) {
      toFun := (sectionsEquiv a D.unop).symm
      map_add' := map_add _
      map_smul' := fun r s => sections_symm_smul a (U := D.unop) r s }
    naturality := by
      intro D E i
      ext s
      exact sections_symm_res a i.unop.le s } }
  hom_inv_id := by ext D s; exact (sectionsEquiv a D.unop).symm_apply_apply s
  inv_hom_id := by ext D s; exact (sectionsEquiv a D.unop).apply_symm_apply s

/-- Oka's third coherence theorem on an abstract reduced complex space. -/
theorem weak_coherent [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) : Coherent A.R (weakModule a) :=
  coherent_via_iso (moduleEquiv a).symm (coherent a)
end Oka.Grauert.Normalize
