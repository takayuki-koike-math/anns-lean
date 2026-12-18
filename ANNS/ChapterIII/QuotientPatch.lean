module

public import ANNS.ChapterIII.ComplexModels
public import ANNS.ChapterIII.OpenFactorization

/-! # ANNS III.2.36. Open windows from quotient models and descent of coherence -/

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

open LocallyRingedSpace.IsOpenImmersion

structure QuotientPatch (R : LocRingSpC) (p : R.space) where
  dim : ℕ
  domain : Opens (H dim)
  ideal : DefiningIdeal (model domain)
  coherent : ideal.IsCoherent
  i : ideal.object ⟶ R
  immersion : LocallyRingedSpace.IsOpenImmersion i.val
  center : ideal.base
  atCenter : i.val.base center = p

attribute [instance] QuotientPatch.immersion

def QuotientPatch.ofIso (hx : x ∈ U) {D : Opens (H n)} (J : DefiningIdeal (model D))
    (hJ : J.IsCoherent) (e : R.restrict U ≅ J.object) : QuotientPatch R x where
  dim := n
  domain := D
  ideal := J
  coherent := hJ
  i := e.inv ≫ LocRingSpC.inclusion R U
  immersion := by
    change LocallyRingedSpace.IsOpenImmersion
      ((LocRingSpC.forget.mapIso e).inv ≫ R.space.ofRestrict U.isOpenEmbedding)
    infer_instance
  center := e.hom.val.base ⟨x,hx⟩
  atCenter := congrArg (fun f : R.restrict U ⟶ R.restrict U ↦
    (f.val.base ⟨x,hx⟩ : U).val) e.hom_inv_id

theorem QuotientModeledAt.patch (h : QuotientModeledAt R x) : Nonempty (QuotientPatch R x) := by
  obtain ⟨U,hx,n,D,J,hJ,⟨e⟩⟩ := h
  exact ⟨QuotientPatch.ofIso hx J hJ e⟩

def IsComplexSpace.patch (h : IsComplexSpace R) (p : R.space) : QuotientPatch R p :=
  (h.chart p).patch.some

def openWindow (i : R ⟶ T) [hi : LocallyRingedSpace.IsOpenImmersion i.val] :
    Window.Sections i.val.base hi.base_open (structureSheaf T) (structureSheaf R) where
  push W := extendEquiv i W
  natural j s :=
    ConcreteCategory.congr_hom (inv_naturality i.val (homOfLE j).op) s

end ANNS.ChapterIII.ComplexGeometry
