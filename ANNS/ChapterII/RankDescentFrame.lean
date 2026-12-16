module

public import ANNS.ChapterII.InternalHomFinite
public import ANNS.ChapterII.RingedIso
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # ANNS II.3.103. Rank-r frames on all subopens, with ordinary Fin r indices. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

/-- A basis in the convention τ : E → Rʳ, natural for every smaller open. -/
structure Triv (M : Modules.Mod X) (U : Opens X) (r : ℕ) where
  coord : ∀ {T : Opens X}, T ≤ U → (sec M T ≃ₗ[R X T] (Fin r → R X T))
  res : ∀ {T D : Opens X} (h : T ≤ U) (k : D ≤ T) (a : sec M T) (i : Fin r),
    coord (k.trans h) (resM k a) i = resR k (coord h a i)

namespace Triv

def reindex {I : Type u} (e : InternalHom.Chart M U I) (f : I ≃ Fin r) : Triv M U r where
  coord h := (e.coord h).trans (LinearEquiv.funCongrLeft _ _ f.symm)
  res h k a i := e.res h k a (f.symm i)

def toChart (e : Triv M U r) : InternalHom.Chart M U (ULift.{u} (Fin r)) where
  coord h := (e.coord h).trans (LinearEquiv.funCongrLeft _ _ Equiv.ulift)
  res h k a i := e.res h k a i.down

def restrict (e : Triv M U r) (h : V ≤ U) : Triv M V r where
  coord k := e.coord (k.trans h)
  res k l := e.res (k.trans h) l

theorem res_symm (e : Triv M U r) (h : T ≤ U) (k : D ≤ T) (x : Fin r → R X T) :
    resM k ((e.coord h).symm x) = (e.coord (k.trans h)).symm (resR k ∘ x) := by
  apply (e.coord (k.trans h)).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [e.res h k,LinearEquiv.apply_symm_apply]
  rfl

end Triv

structure Frames (M : Modules.Mod X) (r : ℕ) where
  I : Type u
  U : I → Opens X
  cover : iSup U = ⊤
  e : ∀ i, Triv M (U i) r

namespace Frames

def ofRank (h : Rank M r) : Frames M r := by
  let q := h.choose
  have hq : q.IsLocallyFreeData := h.choose_spec.1
  have he (i : q.I) : Nonempty ((q.generators i).I ≃ Fin r) := h.choose_spec.2 i
  letI (i : q.I) : Finite (q.generators i).I := Finite.of_equiv _ (he i).some.symm
  exact ⟨q.I,q.X,(Opens.coversTop_iff _ _).mp q.coversTop,
    fun i ↦ Triv.reindex (InternalHom.ofTrivialization (Twist.LocalCoordinates.chart q i)) (he i).some⟩

variable (b : Frames M r)

theorem around (x : X) : ∃ i, x ∈ b.U i :=
  Opens.mem_iSup.mp (show x ∈ iSup b.U by rw [b.cover]; trivial)

def lifted : InternalHom.Frames M where
  D x := b.U (b.around x).choose
  cover := eq_top_iff.mpr (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,(b.around x).choose_spec⟩)
  index _ := ULift.{u} (Fin r)
  finite _ := inferInstance
  atPoint x := (b.e (b.around x).choose).toChart

include b in
theorem rank : Rank M r := b.lifted.rank (fun _ ↦ Equiv.ulift)

end Frames

theorem rank_iff : Rank M r ↔ Nonempty (Frames M r) :=
  ⟨fun h ↦ ⟨Frames.ofRank h⟩,fun ⟨b⟩ ↦ b.rank⟩

end ANNS.ChapterII.Ringed.RankDescent
