module

public import Oka.AdicIdeal
public import Oka.AdicScalars

/-! The linear subspaces used for the tower are exactly the powers of the ordinary ideal times the module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Parameter ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l m : List (Coeff S ⊤)}


theorem mem_singleton_smul {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (z : R) (x : V) :
    x ∈ (Ideal.span {z}) • (⊤ : Submodule R V) ↔ ∃ y, z • y = x := by
  let f : V →ₗ[R] V := z • LinearMap.id
  constructor
  · have e : (Ideal.span {z}) • (⊤ : Submodule R V) ≤ f.range := by
      apply Submodule.smul_le.mpr
      intro r hr y _
      obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨w • y,(mul_smul z w y).symm⟩
    exact fun h => e h
  · rintro ⟨y,rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (mem_singleton z)) (Submodule.mem_top : y ∈ _)

theorem mem_generated (l : List (Coeff S ⊤)) (x : G c L p) :
    let _ := ring D
    let _ := scalars D c p L
    x ∈ (generated l • (⊤ : Submodule (Coeff S ⊤) (G c L p))) ↔
      x ∈ multiples D c p L l := by
  let _ := ring D
  let _ := scalars D c p L
  dsimp only
  induction l generalizing x with
  | nil =>
    have he : generated ([] : List (Coeff S ⊤)) = ⊥ := by simp [generated]
    rw [he,Submodule.bot_smul,multiples,Submodule.mem_bot,Submodule.mem_bot]
  | cons z l ih =>
    rw [generated_cons,Submodule.sup_smul,Submodule.mem_sup,mem_cons]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨y,rfl⟩ := (mem_singleton_smul z a).mp ha
      exact ⟨y,b,(ih b).mp hb,rfl⟩
    · rintro ⟨y,b,hb,rfl⟩
      exact ⟨_,(mem_singleton_smul z _).mpr ⟨y,rfl⟩,_,(ih b).mpr hb,rfl⟩

theorem power_submodule (L : SheafOfModules.{0} S) (l : List (Coeff S ⊤)) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p L
    let _ := scalarTower D c p L
    (generated l ^ n • (⊤ : Submodule (Coeff S ⊤) (G c L p))).restrictScalars ℂ =
      multiples D c p L (mixed l n) := by
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p L
  let _ := scalarTower D c p L
  dsimp only
  rw [← generated_mixed]
  ext x
  exact mem_generated D c p _ x

end Oka.Grauert.Adic
