module

public import ANNS.ChapterIII.FiniteFibreSections
public import ANNS.ChapterIII.NilradicalSheaf

/-! # ANNS III.2.54. The pullbacks at a finite fibre detect germs modulo nilpotents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace FiniteDimension

open Dimension
open Atlas.Ramification (FiniteMap)
open Oka.Transfer (pre pre_le Fiber FiniteOver)
open scoped ENat

variable (f : R ⟶ T) {Y : Opens T.space} {y : T.space}

def stalk (x : R.space) (hx : f.val.base x = y) : LocalRing T y →+* LocalRing R x :=
  hx ▸ localMap f x

def kernelAt (y : T.space) (u : Fiber (base f) y) : Ideal (LocalRing T y) :=
  RingHom.ker (stalk f u.val u.property)

theorem pull_germ (u : R.space) (hu : f.val.base u = y) (hy : y ∈ Y)
    (huY : u ∈ pre (base f) Y) (s : Sections T.space Y) :
    stalk f u hu (germAt T hy s) = germAt R huY (f.val.c.app (op Y) s) := by
  subst y
  exact PresheafedSpace.stalkMap_germ_apply f.val.toHom Y u hy s

theorem detect (hT : IsComplexSpace T) (hf : FiniteMap f)
    (hs : Function.Surjective f.val.base) (z : LocalRing T y)
    (hz : ∀ u : Fiber (base f) y, z ∈ kernelAt f y u) :
    z ∈ (⊥ : Ideal (LocalRing T y)).radical := by
  obtain ⟨U,hy,s,rfl⟩ := T.space.presheaf.exists_germ_eq z
  let V := pre (base f) U
  let t : Sections R.space V := f.val.c.app (op U) s
  have h0 (u : Fiber (base f) y) : ∀ hu : u.val ∈ V, germAt R hu t = 0 := fun hu ↦
    (pull_germ f u.val u.property hy hu s).symm.trans (hz u)
  have hu (u : Fiber (base f) y) : u.val ∈ V := by
    change base f u.val ∈ U
    rwa [u.property]
  have hv (u : Fiber (base f) y) : germAt R (hu u) t ∈
      (DefiningIdeal.zero R).atPoint u.val := by
    rw [h0 u]
    exact Ideal.zero_mem _
  choose D i hd he using fun u ↦ ((DefiningIdeal.zero R).germ_mem_iff (hu u) t).mp (hv u)
  obtain ⟨W,hw,hw'⟩ := (finite_over f hf).closed y (⨆ u, D u)
    fun u ↦ Opens.mem_iSup.mpr ⟨u,hd u⟩
  rw [← Reduction.atPoint,Reduction.nil_eq hT]
  apply (vanishing_germ hy s).mpr
  filter_upwards [W.isOpen.eventually_mem hw] with w h hwU _
  obtain ⟨p,rfl⟩ := hs w
  obtain ⟨u,hp⟩ := Opens.mem_iSup.mp (hw' (show p ∈ pre (base f) W from h))
  have ez := (DefiningIdeal.zero_onOpen _).mp (he u)
  have hh : germAt R (show p ∈ V from hwU) t = 0 :=
    (germAt_res (i u).le hp t).symm.trans
      ((congrArg (germAt R hp) ez).trans (map_zero (germAt R hp)))
  refine (LocRingSpC.remark_3_95 f (V := U) ⟨p,hwU⟩ s).symm.trans ?_
  exact (R.value_eq_zero (U := V) ⟨p,hwU⟩ t).mpr (hh.symm ▸ Ideal.zero_mem _)

end FiniteDimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
