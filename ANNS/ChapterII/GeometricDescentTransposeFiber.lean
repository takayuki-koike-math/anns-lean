module

public import ANNS.ChapterII.GeometricDescentTranspose

/-! # ANNS II.3.103. Functoriality and the formula for every functional in a fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

section
variable {V W : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)]
    {P : Regular B V} {Q : Regular B W}
    {D' : Regular B (DualFiber V)} {E' : Regular B (DualFiber W)}

namespace Duality
variable (a : Duality P D' evaluation) (b : Duality Q E' evaluation)

theorem transpose_fiber (u : P.sheaf ⟶ Q.sheaf) (q : ∀ x, V x →L[ℂ] W x)
    (hq : ∀ {T : Opens S} (v : sec P.sheaf T) (x : T),
      Q.ev (u.val.app (op T) v) x = q x.val (P.ev v x))
    (t : ∀ x, DualFiber W x →L[ℂ] DualFiber V x)
    (ht : ∀ {T : Opens S} (v : sec E'.sheaf T) (x : T),
      D'.ev ((a.transpose b u).val.app (op T) v) x = t x.val (E'.ev v x))
    (x : S) (φ : DualFiber W x) :
    t x φ = φ.comp (q x) := by
  let e := (b.basis x).f
  let z := e.constantSection (le_refl (b.patch x)) (e.read x φ)
  let y : b.patch x := ⟨x,b.mem x⟩
  have he : E'.ev z y = φ := e.left x (b.mem x) φ
  have hd := a.transpose_apply b u q hq z y
  rw [ht,he] at hd
  exact hd

variable {L : S → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)]
    {R' : Regular B L} {G' : Regular B (DualFiber L)}

theorem transpose_comp (c : Duality R' G' evaluation)
    (u : P.sheaf ⟶ Q.sheaf) (v : Q.sheaf ⟶ R'.sheaf) :
    a.transpose c (u ≫ v) = b.transpose c v ≫ a.transpose b u := by
  have he : InternalHom.dualMap (u ≫ v) = InternalHom.dualMap v ≫ InternalHom.dualMap u :=
    (InternalHom.dualFunctor (space B)).map_comp v.op u.op
  simp [transpose,he]

end Duality

end

open scoped Bundle
open FiberBundle
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
variable [FiniteDimensional ℂ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W] [FiniteDimensional ℂ G]

namespace Continuous
variable (u : (continuousSections F V).sheaf ⟶ (continuousSections G W).sheaf)

theorem transpose_section (z : sec (continuousSections (G →L[ℂ] ℂ) (DualFiber W)).sheaf U)
    (x : U) :
    (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).ev
        (((paired F V).transpose (paired G W) u).val.app (op U) z) x =
      ((continuousSections (G →L[ℂ] ℂ) (DualFiber W)).ev z x).comp
        ((continuousHomEquiv u).val x.val) :=
  (paired F V).transpose_apply (paired G W) u _ (fun v y ↦ continuousHomEquiv_apply u v y) z x

theorem transpose_fiber (x : S) (φ : DualFiber W x) :
    (continuousHomEquiv ((paired F V).transpose (paired G W) u)).val x φ =
      φ.comp ((continuousHomEquiv u).val x) :=
  (paired F V).transpose_fiber (paired G W) u _ (fun v y ↦ continuousHomEquiv_apply u v y) _
    (fun v y ↦ continuousHomEquiv_apply _ v y) x φ

end Continuous

end ANNS.ChapterII.Ringed.GeometricDescent
