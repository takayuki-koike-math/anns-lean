module

public import ANNS.ChapterIII.ExponentialChart

/-! # ANNS III.2.137. Gluing local exponentials and compatibility with restrictions -/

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

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open LocRingSpC (extend imageOpen)

theorem local_exp (h : IsComplexSpace R) (s : Sections R.space U) (x : U) :
    ∃ (V : Opens R.space) (j : V ≤ U), x.val ∈ V ∧
      ∃ t : Sections R.space V, On R (R.space.presheaf.map (homOfLE j).op s) t := by
  let P := h.patch x.val
  let i := P.i
  let Z := (Opens.map i.val.base).obj U
  have hx : P.center ∈ Z := show P.i.val.base P.center ∈ U from P.atCenter.symm ▸ x.property
  obtain ⟨V,j,hv,t,ht⟩ := on_quotient P.ideal (B:=Z) (i.val.c.app (op U) s) P.center hx
  let e : imageOpen i V ≤ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact j hp
  refine ⟨imageOpen i V,e,⟨P.center,hv,P.atCenter⟩,extend i V t,?_⟩
  rintro ⟨_,p,hp,rfl⟩
  rw [germAt_res]
  apply Graph.openImage i p
  have hs : openStalk i p (germAt R (U:=U) (x:=i.val.base p) (j hp) s) =
      germAt P.ideal.object (U:=Z) (j hp) (i.val.c.app (op U) s) :=
    PresheafedSpace.stalkMap_germ_apply i.val.toHom U p (j hp) s
  exact (congrArg₂ Graph (hs.trans (germAt_res j hp _).symm) (extend_germ i t hp)).mpr
    (ht ⟨p,hp⟩)

theorem exists_exp (h : IsComplexSpace R) (s : Sections R.space U) :
    ∃ t : Sections R.space U, On R s t := by
  choose V j hv t ht using local_exp h s
  have hc : TopCat.Presheaf.IsCompatible R.space.presheaf V t := by
    intro p q
    apply TopCat.Presheaf.section_ext R.space.sheaf (V p ⊓ V q)
    intro y hy
    let _ := h.noetherian y
    have a := (ht p).res (show V p ⊓ V q ≤ _ from inf_le_left) ⟨y,hy⟩
    have b := (ht q).res (show V p ⊓ V q ≤ _ from inf_le_right) ⟨y,hy⟩
    rw [germAt_res,germAt_res] at a b
    exact a.unique b
  have hcov : U ≤ iSup V := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hv _⟩
  obtain ⟨v,he,_⟩ := R.space.sheaf.existsUnique_gluing' V U (fun p ↦ homOfLE (j p))
    hcov t hc
  refine ⟨v,fun p => ?_⟩
  exact (congrArg₂ Graph (germAt_res (j p) (hv p) s)
    ((congrArg (germAt R (hv p)) (he p).symm).trans (germAt_res (j p) (hv p) v))).mp
      (ht p ⟨p.val,hv p⟩)

def exp (h : IsComplexSpace R) (s : Sections R.space U) := (exists_exp h s).choose

theorem on_exp (h : IsComplexSpace R) (s : Sections R.space U) : On R s (exp h s) :=
  (exists_exp h s).choose_spec

theorem exp_res (h : IsComplexSpace R) (s : Sections R.space U) (i : V ≤ U) :
    exp h (R.space.presheaf.map (homOfLE i).op s) =
      R.space.presheaf.map (homOfLE i).op (exp h s) :=
  (on_exp h _).unique h ((on_exp h s).res i)

theorem exp_value (h : IsComplexSpace R) (s : Sections R.space U) (x : U) :
    R.value x (exp h s) = e0 (R.value x s) := (on_exp h s x).value

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
