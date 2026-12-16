module

public import ANNS.ChapterII.ContinuousAtlasClassification
public import Mathlib.Algebra.Group.TransferInstance

/-! # ANNS II.3.86. Tensor product on the quotient of actual line bundles

The product bundle is glued by multiplying the original coordinate changes
on the cover by all pairwise intersections. The proof identifies this
geometric construction with addition of Čech classes. The group instance
is scoped to this namespace.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace ANNS.ChapterII.ContinuousAtlas
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
attribute [local instance] has_ext

variable {X : TopCat.{0}} {ι κ τ : Type} {U : ι → Opens X} {V : κ → Opens X}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Transition data on the common refinement. -/
def tensorData (c : Cocycle ι X G) (e : Cocycle κ X G) : Cocycle (ι × κ) X G where
  U := sets (common c e)
  isOpen_U p := (common c e p).isOpen
  cover := covers (common_cover c e)
  transition i j x := c.transition i.1 j.1 x * e.transition i.2 j.2 x
  continuousOn_transition i j :=
    ((c.continuousOn_transition _ _).mono (t := sets (common c e) i ∩ sets (common c e) j) (fun _ h ↦ ⟨h.1.1,h.2.1⟩)).mul
      ((e.continuousOn_transition _ _).mono (t := sets (common c e) i ∩ sets (common c e) j) (fun _ h ↦ ⟨h.1.2,h.2.2⟩))
  cocycle i j k x hi hj hk := by
    rw [mul_mul_mul_comm,c.cocycle _ _ _ _ hi.1 hj.1 hk.1,e.cocycle _ _ _ _ hi.2 hj.2 hk.2]

theorem cech_tensor (c : Cocycle ι X G) (e : Cocycle κ X G) :
    cech (tensorData c e) = cech c + cech e := by
  let r : OrderedCech.Refinement (opens c) (common c e) := ⟨Prod.fst,fun _ ↦ inf_le_left⟩
  let s : OrderedCech.Refinement (opens e) (common c e) := ⟨Prod.snd,fun _ ↦ inf_le_right⟩
  have h : edges (tensorData c e) = pull (sheaf X G).obj r 1 (edges c) +
      pull (sheaf X G).obj s 1 (edges e) := rfl
  unfold cech
  rw [← leg_apply _ _ _ (common_cover c e) r,← leg_apply _ _ _ (common_cover c e) s,
    cl_pull,cl_pull,← map_add,← cl_add]
  exact congrArg (leg (sheaf X G).obj 1 (common_cover c e)) (cl_eq_mk _ _ _ _ h)

def dualData (c : Cocycle ι X G) : Cocycle ι X G where
  U := c.U
  isOpen_U := c.isOpen_U
  cover := c.cover
  transition i j x := (c.transition i j x)⁻¹
  continuousOn_transition i j := (c.continuousOn_transition i j).inv
  cocycle i j k x hi hj hk := by rw [← mul_inv,c.cocycle i j k x hi hj hk]

theorem cech_dual (c : Cocycle ι X G) : cech (dualData c) = - cech c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cech_tensor]
  let P := sheaf X G
  let a := tensorData (dualData c) c
  let r : OrderedCech.Refinement (opens c) (opens a) := ⟨Prod.snd,fun _ ↦ inf_le_right⟩
  let s : OrderedCech.Refinement (opens c) (opens a) := ⟨Prod.fst,fun _ ↦ inf_le_left⟩
  have eq : edges a = pull P.obj r 1 (edges c) - pull P.obj s 1 (edges c) := by
    funext t
    apply Subtype.ext
    funext x
    apply Additive.toMul.injective
    change (c.transition (t 0).1 (t 1).1 x.val)⁻¹ * c.transition (t 0).2 (t 1).2 x.val =
      c.transition (t 0).2 (t 1).2 x.val / c.transition (t 0).1 (t 1).1 x.val
    rw [div_eq_mul_inv,mul_comm]
  have hc := closed a
  let u := cl (edges c) (closed c)
  have e : cl (edges a) hc = onH P.obj r 1 u - onH P.obj s 1 u := by
    unfold u
    rw [cl_pull,cl_pull,← cl_sub]
    exact cl_eq_mk _ _ _ _ eq
  change leg P.obj 1 (total a) (cl (edges a) hc) = 0
  rw [e,map_sub,leg_apply _ _ (total c) (total a) r,leg_apply _ _ (total c) (total a) s,sub_self]

def tensorBundle (P Q : Presentation X ℂˣ ℂ) : Presentation X ℂˣ ℂ :=
  (Datum.mk (P.Index × Q.Index) (tensorData P.atlas.cocycle Q.atlas.cocycle)).bundle ℂ

def dualBundle (P : Presentation X ℂˣ ℂ) : Presentation X ℂˣ ℂ :=
  (Datum.mk P.Index (dualData P.atlas.cocycle)).bundle ℂ

scoped instance lineGroup (X : TopCat.{0}) : AddCommGroup (LineClass.Lines X) :=
  (lineEquiv X).addCommGroup

def lineAddEquiv (X : TopCat.{0}) : LineClass.Lines X ≃+ Global (units X) 1 :=
  (lineEquiv X).addEquiv

theorem bundleClass_tensor (P Q : Presentation X ℂˣ ℂ) :
    bundleClass (tensorBundle P Q) = bundleClass P + bundleClass Q := by
  apply (lineAddEquiv X).injective
  rw [map_add]
  exact cech_tensor P.atlas.cocycle Q.atlas.cocycle

theorem bundleClass_dual (P : Presentation X ℂˣ ℂ) :
    bundleClass (dualBundle P) = - bundleClass P := by
  apply (lineAddEquiv X).injective
  rw [map_neg]
  exact cech_dual P.atlas.cocycle

def chernAddEquiv (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] :
    LineClass.Lines X ≃+ Hs (GX X ℤ) 2 :=
  (lineAddEquiv X).trans (example_3_86 X)

theorem chern_tensor [T2Space X] [ParacompactSpace X]
    (P Q : Presentation X ℂˣ ℂ) : chern (tensorBundle P Q).atlas.cocycle =
      chern P.atlas.cocycle + chern Q.atlas.cocycle := by
  change chernAddEquiv X (bundleClass (tensorBundle P Q)) = _
  rw [bundleClass_tensor,map_add]
  rfl

theorem chern_dual [T2Space X] [ParacompactSpace X]
    (P : Presentation X ℂˣ ℂ) : chern (dualBundle P).atlas.cocycle = - chern P.atlas.cocycle := by
  change chernAddEquiv X (bundleClass (dualBundle P)) = _
  rw [bundleClass_dual,map_neg]
  rfl

end ANNS.ChapterII.ContinuousAtlas
