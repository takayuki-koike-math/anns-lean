module

public import Oka.FlatRowPower

/-! Additive evaluation of finite powers, for stalks on the source and on terms of the relative complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N L : SheafOfModules.{0} R} {n m : ℕ}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

structure Values (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) where
  space : SheafOfModules.{0} R → Type
  [ab : ∀ M, AddCommGroup (space M)]
  [modu : ∀ M, Module ℂ (space M)]
  map : ∀ {M N}, (M ⟶ N) → (space M →ₗ[ℂ] space N)
  identity : ∀ {M} (x : space M), map (𝟙 M) x = x
  comp : ∀ {M N L} (f : M ⟶ N) (g : N ⟶ L) (x : space M), map (f ≫ g) x = map g (map f x)
  add : ∀ {M N} (f g : M ⟶ N) (x : space M), map (f+g) x = map f x + map g x

attribute [instance] Values.ab Values.modu

variable (V : Values R)

theorem Values.zero (x : V.space M) : V.map (0 : M ⟶ N) x = 0 := by
  have h := V.add (0 : M ⟶ N) 0 x
  rw [zero_add] at h
  exact (add_left_cancel (show V.map (0 : M ⟶ N) x + V.map (0 : M ⟶ N) x =
    V.map (0 : M ⟶ N) x + 0 by rw [← h,add_zero]))

theorem Values.sum {I : Type} [Fintype I] (a : I → (M ⟶ N)) (x : V.space M) :
    V.map (∑ i, a i) x = ∑ i, V.map (a i) x := by
  let h : (M ⟶ N) →+ V.space N := ⟨⟨fun f => V.map f x,V.zero x⟩,fun f g => V.add f g x⟩
  exact map_sum h a _

def Values.pack (a : Fin n → V.space M) : V.space (copies M n) :=
  ∑ i, V.map (putAt M i) (a i)

theorem Values.unpack (a : Fin n → V.space M) (i : Fin n) :
    V.map (takeAt M i) (V.pack a) = a i := by
  rw [Values.pack,map_sum,Finset.sum_eq_single i]
  · rw [← V.comp,biproduct.ι_π_self,V.identity]
  · intro j _ h
    rw [← V.comp,biproduct.ι_π_ne _ h,V.zero]
  · simp

theorem Values.total (x : V.space (copies M n)) :
    V.pack (fun i => V.map (takeAt M i) x) = x := by
  simp only [Values.pack,← V.comp,← V.sum]
  rw [show ∑ i : Fin n, takeAt M i ≫ putAt M i = 𝟙 _ from biproduct.total,V.identity]

theorem Values.ext {x y : V.space (copies M n)}
    (h : ∀ i, V.map (takeAt M i) x = V.map (takeAt M i) y) : x = y :=
  (V.total x).symm.trans ((congrArg V.pack (funext h)).trans (V.total y))
end Oka.Grauert.Perfect
