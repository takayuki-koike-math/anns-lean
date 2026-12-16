module

public import Oka.StalkBasis
public import Mathlib.RingTheory.LocalRing.Module

/-! Local freeness of a coherent sheaf is equivalent to flatness at a single stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


abbrev FreeAt : Prop :=
  let _ := structureAt c M p
  Module.Free (stalk S p) (G c M p)

abbrev FlatAt : Prop :=
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  Module.Flat (stalk S p) (G c M p)

theorem free_of_near {r : ℕ} (h : FreeNear M p r) : FreeAt c M p := by
  let _ := structureAt c M p
  obtain ⟨U,hp,I,fI,_,⟨e⟩⟩ := h
  have he := frame_basis c M p (frame_of_iso e) hp
  exact Module.Free.of_basis (Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ he).symm)

include D in
theorem free_basis (hM : M.IsFiniteType) (h : FreeAt c M p) :
    ∃ (r : ℕ) (v : Fin r → G c M p), Function.Bijective (synthesized c M p v) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  let _ := StalkRing.nontrivial D p
  have := StalkModule.finite c M p hM
  have : Module.Free (stalk S p) (G c M p) := h
  let v := Module.finBasis (stalk S p) (G c M p)
  refine ⟨_,v,?_⟩
  have e : ⇑(synthesized c M p v) = ⇑v.equivFun.symm := by
    funext z
    rw [Module.Basis.equivFun_symm_apply]
    rfl
  rw [e]
  exact v.equivFun.symm.bijective

include D

theorem free_iff (hM : Coherent S M) :
    FreeAt c M p ↔ ∃ r, FreeNear M p r := by
  constructor
  · intro h
    obtain ⟨r,v,hv⟩ := free_basis D c M p hM.1 h
    exact ⟨_,near_of_basis c M p v hM hv⟩
  · rintro ⟨r,hr⟩
    exact free_of_near c M p hr

include b in
theorem flat_iff (hM : Coherent S M) :
    FlatAt D c M p ↔ ∃ r, FreeNear M p r := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  let _ := structureAt c M p
  have := StalkModule.finite c M p hM.1
  rw [← free_iff D c M p hM]
  constructor
  · intro h
    have : Module.Flat (stalk S p) (G c M p) := h
    exact Module.free_of_flat_of_isLocalRing
  · intro h
    have : Module.Free (stalk S p) (G c M p) := h
    exact Module.Flat.of_free

include b in
theorem flat_open (hM : Coherent S M) : IsOpen {p | FlatAt D c M p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨r,h⟩ := (flat_iff D c M y b hM).mp hy
  exact (FreeNear.eventually M y h).mono fun z hz => (flat_iff D c M z b hM).mpr ⟨r,hz⟩

end Oka.Grauert.LocalRank
