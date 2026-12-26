module

public import ANNSUedaBridge.JetCohomologyLeray

/-! # ANNS IV.2.28. Stabilization of images in each individual cohomology group -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


section Finite
variable (D : ℕᵒᵖ ⥤ AddCommGrpCat.{0}) [∀ i, Module ℂ (D.obj i)]

def LinearTransitions : Prop :=
  ∀ {i j : ℕᵒᵖ} (f : i ⟶ j) (z : ℂ) (x : D.obj i), D.map f (z • x) = z • D.map f x

variable (a : LinearTransitions D)

def linearDown {i j : ℕ} (e : i ≤ j) : D.obj (op j) →ₗ[ℂ] D.obj (op i) where
  toFun := D.map (homOfLE e).op
  map_add' := map_add _
  map_smul' := a _

theorem down_comp {i j k : ℕ} (u : i ≤ j) (v : j ≤ k) (s : D.obj (op k)) :
    linearDown D a u (linearDown D a v s) = linearDown D a (u.trans v) s :=
  (ConcreteCategory.congr_hom (D.map_comp (homOfLE v).op (homOfLE u).op) s).symm

def images (m : ℕ) : ℕ →o (Submodule ℂ (D.obj (op m)))ᵒᵈ where
  toFun k := OrderDual.toDual (LinearMap.range (linearDown D a (Nat.le_add_right m k)))
  monotone' := by
    intro k l h
    change LinearMap.range (linearDown D a (Nat.le_add_right m l)) ≤
      LinearMap.range (linearDown D a (Nat.le_add_right m k))
    rintro _ ⟨s,rfl⟩
    exact ⟨linearDown D a (Nat.add_le_add_left h m) s,down_comp D a _ _ _⟩

include a in
theorem ml_finite (h : ∀ i, FiniteDimensional ℂ (D.obj i)) : Towers.ML D := by
  rintro ⟨m⟩
  have := h (op m)
  obtain ⟨k,hk⟩ := IsArtinian.monotone_stabilizes (images D a m)
  refine ⟨op (m+k),(homOfLE (Nat.le_add_right m k)).op,?_⟩
  rintro ⟨n⟩ g x ⟨y,rfl⟩
  have hm : m ≤ n := leOfHom g.unop
  have e : LinearMap.range (linearDown D a (Nat.le_add_right m k)) =
      LinearMap.range (linearDown D a (Nat.le_add_right m (k+n))) :=
    congrArg OrderDual.ofDual (hk _ (Nat.le_add_right k n))
  have w : linearDown D a (Nat.le_add_right m k) y ∈
      LinearMap.range (linearDown D a (Nat.le_add_right m (k+n))) := by
    rw [← e]
    exact LinearMap.mem_range_self _ _
  obtain ⟨z,hz⟩ := w
  have hn : n ≤ m + (k+n) := by omega
  exact ⟨linearDown D a hn z,(down_comp D a hm hn z).trans hz⟩

end Finite

end JetCohomology
end ANNS.ChapterIV.SteinLimit
