module

public import ANNS.ChapterII.InternalHomSections

/-! # ANNS II.3.103, II.3.108. Bases on an open set that restrict to bases on all smaller opens. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

open Twist.LocalCoordinates
variable {I : Type u}

structure Chart (M : Modules.Mod X) (U : Opens X) (I : Type u) where
  coord : ∀ {V : Opens X}, V ≤ U → (sec M V ≃ₗ[R X V] (I → R X V))
  res : ∀ {V T : Opens X} (h : V ≤ U) (k : T ≤ V) (s : sec M V) (j : I),
    coord (k.trans h) (resM k s) j = resR k (coord h s j)

def IsFramed (M : Modules.Mod X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ I : Type u, Finite I ∧ Nonempty (Chart M U I)

def ofTrivialization [Finite I] (e : Trivialization M U I) : Chart M U I where
  coord h := coords e h
  res h k s j := coords_res e h k s j

theorem framed (h : FiniteLocallyFree M) : IsFramed M := by
  obtain ⟨q,hq,hf⟩ := h
  intro x
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  have hf' := (hf.isFiniteType i).finite
  exact ⟨q.X i,hi,_,hf',⟨ofTrivialization (chart q i)⟩⟩

namespace Chart
variable (e : Chart M U I)
open scoped Classical

def basis (h : V ≤ U) (j : I) : sec M V :=
  (e.coord h).symm (fun i ↦ if i = j then 1 else 0)

theorem coord_basis (h : V ≤ U) (i j : I) :
    e.coord h (e.basis h j) i = if i = j then 1 else 0 := by
  rw [basis,LinearEquiv.apply_symm_apply]

theorem basis_res (h : V ≤ U) (k : T ≤ V) (j : I) :
    resM k (e.basis h j) = e.basis (k.trans h) j := by
  apply (e.coord _).injective
  funext i
  rw [e.res h k,e.coord_basis,e.coord_basis]
  split <;> simp

variable [Fintype I]
theorem expansion (h : V ≤ U) (s : sec M V) :
    ∑ j, e.coord h s j • e.basis h j = s := by
  apply (e.coord h).injective
  funext i
  simp [map_sum,Finset.sum_apply,e.coord_basis]

end Chart

end ANNS.ChapterII.Ringed.InternalHom
