module

public import ANNS.ChapterI.SubdivisionFiniteChains
public import ANNS.ChapterI.SimplicialCochainDifferential

/-! # Linear extension from actual integer simplex generators

Unlike complex coefficient duals, these extensions take values in any
integer module, including the actual chain groups themselves.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial DirectSum BigOperators Classical

namespace ANNS.SimplicialChains

open SimplicialCochains
universe u v
variable (X : SSet.{u})

abbrev Chain (n : ℕ) := (integerComplex X).X n

def generator {n : ℕ} (s : X _⦋n⦌) : Chain X n :=
  (X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1)

variable {M : Type v} [AddCommGroup M] [Module ℤ M]

def scalarExtension (z : M) : ULift.{u} ℤ →ₗ[ℤ] M :=
  (LinearMap.toSpanSingleton ℤ M z).comp
    ({ toFun := ULift.down,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : ULift.{u} ℤ →ₗ[ℤ] ℤ)

def lift (n : ℕ) (v : X _⦋n⦌ → M) : Chain X n →ₗ[ℤ] M :=
  (DirectSum.toModule ℤ _ M (fun s ↦ scalarExtension (v s))).comp
    (chainDirectSumEquiv X n).toLinearMap

theorem lift_generator (n : ℕ) (v : X _⦋n⦌ → M) (s : X _⦋n⦌) :
    lift X n v (generator X s)=v s := by
  have he : generator X s=(chainDirectSumEquiv X n).symm
      (DirectSum.lof ℤ _ (fun _ ↦ ULift.{u} ℤ) s (ULift.up 1)) :=
    (chainDirectSumEquiv_symm_lof X n s (ULift.up 1)).symm
  rw [he]
  simp only [lift,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    DirectSum.toModule_lof]
  simp [scalarExtension]

theorem linearMap_ext (n : ℕ) {f g : Chain X n →ₗ[ℤ] M}
    (h : ∀ s,f (generator X s)=g (generator X s)) : f=g := by
  apply LinearMap.ext
  intro x
  have hx := chains_mem_of_generators X n (f-g).ker (fun s ↦ by
    change f (generator X s)-g (generator X s)=0
    exact sub_eq_zero.mpr (h s)) x
  exact sub_eq_zero.mp hx

theorem boundary_generator (n : ℕ) (s : X _⦋n+1⦌) :
    ((integerComplex X).d (n+1) n).hom (generator X s)=
      ∑ i : Fin (n+2),(-1 : ℤ)^i.val • generator X (X.δ i s) :=
  chain_boundary_generator X n s

variable {X} {Y : SSet.{u}}

def pushforward (f : X ⟶ Y) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  ((SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))).f n).hom

theorem pushforward_generator (f : X ⟶ Y) (n : ℕ) (s : X _⦋n⦌) :
    pushforward f n (generator X s)=generator Y (f.app _ s) := by
  exact congrArg (fun k : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (integerComplex Y).X n ↦ k.hom (ULift.up 1))
    (SSet.ι_chainComplexMap_f X Y f (ModuleCat.of ℤ (ULift.{u} ℤ)) s)

theorem pushforward_boundary (f : X ⟶ Y) (i j : ℕ) (x : Chain X i) :
    pushforward f j (((integerComplex X).d i j).hom x)=
      ((integerComplex Y).d i j).hom (pushforward f i x) := by
  exact congrArg (fun k : (integerComplex X).X i ⟶ (integerComplex Y).X j ↦ k.hom x)
    ((SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))).comm i j).symm

theorem pushforward_comp {Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : Chain X n) :
    pushforward (f ≫ g) n x=pushforward g n (pushforward f n x) := by
  have h : pushforward (f ≫ g) n=(pushforward g n).comp (pushforward f n) := by
    apply linearMap_ext
    intro s
    simp only [LinearMap.comp_apply,pushforward_generator]
    rfl
  exact congrArg (fun k : Chain X n →ₗ[ℤ] Chain Z n ↦ k x) h

theorem pushforward_id (n : ℕ) (x : Chain X n) : pushforward (𝟙 X) n x=x := by
  have h : pushforward (𝟙 X) n=LinearMap.id := by
    apply linearMap_ext
    intro s
    rw [pushforward_generator]
    rfl
  exact congrArg (fun k : Chain X n →ₗ[ℤ] Chain X n ↦ k x) h

end ANNS.SimplicialChains
