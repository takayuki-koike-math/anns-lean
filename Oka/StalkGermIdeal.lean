module

public import Oka.StalkModuleKrull
public import Oka.AdicByIdeal

/-! The extension of a global ideal to the local ring acts on the stalk by the sum of the ranges of its generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
variable (c) (M) (p)
variable (D : Thickening S B)
open Adic


abbrev germIdeal (l : List (Coeff S ⊤)) : Ideal (stalk S p) :=
  Ideal.map (StalkRing.global S p) (ideal l)

theorem germIdeal_le (l : List (Coeff S ⊤)) (I : Ideal (stalk S p)) :
    germIdeal p l ≤ I ↔ ∀ z ∈ l, StalkRing.global S p z ∈ I := by
  rw [germIdeal,Ideal.map_le_iff_le_comap,ideal,Ideal.span_le]
  rfl

theorem germIdeal_maximal (l : List (Coeff S ⊤)) :
    germIdeal p l ≤ maximal D p ↔ Vanishes D l p :=
  by simp only [germIdeal_le,mem_maximal,eval_global,Vanishes]

include D in
theorem germIdeal_cons (z : Coeff S ⊤) (l : List (Coeff S ⊤)) :
    germIdeal p (z::l) = Ideal.span {StalkRing.global S p z} ⊔ germIdeal p l := by
  let _ := Adic.ring D
  change Ideal.map (StalkRing.global S p) (Adic.generated (z::l)) = _
  rw [generated_cons,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  rfl

theorem germIdeal_power (l : List (Coeff S ⊤)) (n : ℕ) :
    let _ := StalkRing.ring D p
    germIdeal p (mixed l n) = germIdeal p l ^ n := by
  let _ := StalkRing.ring D p
  let _ := Adic.ring D
  change Ideal.map (StalkRing.global S p) (Adic.generated (mixed l n)) =
    Ideal.map (StalkRing.global S p) (Adic.generated l) ^ n
  rw [generated_mixed,Ideal.map_pow]

theorem mem_germIdeal (l : List (Coeff S ⊤)) (x : G c M p) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    x ∈ (germIdeal p l • (⊤ : Submodule (stalk S p) (G c M p))) ↔
      x ∈ multiples D c p M l := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  dsimp only
  induction l generalizing x with
  | nil =>
    have he : germIdeal p ([] : List (Coeff S ⊤)) = ⊥ := by simp [germIdeal,ideal]
    rw [he,Submodule.bot_smul,multiples,Submodule.mem_bot,Submodule.mem_bot]
  | cons z l ih =>
    rw [germIdeal_cons p D,Submodule.sup_smul,Submodule.mem_sup,mem_cons]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨y,rfl⟩ := (mem_singleton_smul _ a).mp ha
      exact ⟨y,b,(ih b).mp hb,congrArg (· + b) (global_act c M p D z y).symm⟩
    · rintro ⟨y,b,hb,rfl⟩
      exact ⟨_,(mem_singleton_smul _ _).mpr ⟨y,global_act c M p D z y⟩,_,(ih b).mpr hb,rfl⟩
end Oka.Grauert.StalkModule
