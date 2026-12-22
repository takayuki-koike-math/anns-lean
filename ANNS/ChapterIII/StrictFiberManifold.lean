module

public import ANNS.ChapterIII.StrictFiberOpen

/-! # ANNS III.2.71–72. Products of manifold charts and their local dimensions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

open LocalCoordinates LocalComparison Atlas ANNS.ChapterIII.ComplexTangent
open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {m r n : ℕ} {Ω : Opens (H m)} {Δ : Opens (H r)} {U : Opens (H (m+r))}

theorem concat_mem (u : Ω) (v : Δ) : concat u v ∈ box Ω Δ := by
  change (Slice.blocks m r) ((Slice.blocks m r).symm (u.val,v.val)) ∈
    ((Ω : Set (H m)) ×ˢ (Δ : Set (H r)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨u.property,v.property⟩

theorem Data.enter_at (b : Block Ω Δ U) (i : model Ω ⟶ R) (j : model Δ ⟶ T)
    (u : Ω) (v : Δ) (hs : concat u v ∈ U) :
    P.coordinates ((P.enter b i j).val.base (⟨concat u v,hs⟩ : U)) = (i.val.base u,j.val.base v) := by
  let z : U := ⟨concat u v,hs⟩
  have he : Slice.blocks m r z.val = (u.val,v.val) := (Slice.blocks m r).apply_symm_apply _
  have hl : b.fst.val.base z = u := Subtype.ext ((b.fst_base z).trans (congrArg Prod.fst he))
  have hr : b.snd.val.base z = v := Subtype.ext ((b.snd_base z).trans (congrArg Prod.snd he))
  rw [P.enter_coords b i j z,hl,hr]

theorem Data.dimension {x : P.obj.space} (hl : ModeledAt R (P.left.val.base x) m)
    (hr : ModeledAt T (P.right.val.base x) r) : ModeledAt P.obj x (m+r) := by
  obtain ⟨a,rfl⟩ := hl.patch
  obtain ⟨c,rfl⟩ := hr.patch
  let b := productBlock a.V c.V
  let z : box a.V c.V := ⟨_,concat_mem a.center c.center⟩
  have he : (P.enter b a.i c.i).val.base z = x := by
    apply P.embedding.injective
    exact (P.enter_at b a.i c.i a.center c.center z.property).trans (Prod.ext a.atCenter c.atCenter)
  let _ := P.enter_open b a.i c.i
  exact Eq.mp (congrArg (fun y => ModeledAt P.obj y (a.dim+c.dim)) he)
    ((model_pure (box a.V c.V) z).open_image (P.enter b a.i c.i))

theorem Data.manifold (h : IsComplexManifold R) (k : IsComplexManifold T) :
    IsComplexManifold P.obj := by
  refine ⟨P.complex.hausdorff,P.complex.countable,fun x => ?_⟩
  obtain ⟨m,hm⟩ := h.chart (P.left.val.base x)
  obtain ⟨r,hr⟩ := k.chart (P.right.val.base x)
  exact ⟨m+r,P.dimension hm hr⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
