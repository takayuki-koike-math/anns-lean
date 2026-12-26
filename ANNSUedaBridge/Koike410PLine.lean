module

public import ANNSUedaBridge.Koike410PClosure

/-! # ANNS V.4.10. Fibre coordinates on the projective line, including the point at infinity -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

variable (D : Presentation B J L) (i : J)

def read (p : Total D) : X × OnePoint ℂ :=
  (base D p, (coord D p).map (D.w i))

def write (p : X × OnePoint ℂ) : Total D :=
  p.2.elim (infinity D p.1) (fun z => embed D (D.put i (p.1,z)))

theorem read_embed (y : Y) :
    read D i (embed D y) = (D.π y,OnePoint.some (D.w i y)) := rfl

theorem read_infinity (x : X) :
    read D i (infinity D x) = (x,OnePoint.infty) := rfl

theorem write_finite (x : X) (z : ℂ) :
    write D i (x,OnePoint.some z) = embed D (D.put i (x,z)) := rfl

theorem write_infinity (x : X) : write D i (x,OnePoint.infty) = infinity D x := rfl

variable {D i}

theorem base_write (h : x ∈ D.U i) (z : OnePoint ℂ) :
    base D (write D i (x,z)) = x := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => exact D.proj i x z h

theorem read_write (h : x ∈ D.U i) (z : OnePoint ℂ) :
    read D i (write D i (x,z)) = (x,z) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => rw [write_finite,read_embed,D.proj _ _ _ h,D.coord _ _ _ h]

theorem write_read (p : Total D) (h : base D p ∈ D.U i) : write D i (read D i p) = p := by
  rcases dichotomy D p with ⟨y,rfl⟩|e
  · rw [read_embed,write_finite,D.recover i y h]
  exact (congrArg (fun a => write D i (read D i a)) e.symm).trans e

theorem read_at_finite (h : D.π y ∈ D.U i) : ContinuousAt (read D i) (embed D y) := by
  apply (open_embedding D).continuousAt_iff.mp
  exact D.reg.continuous.continuousAt.prodMk
    (OnePoint.continuous_coe.continuousAt.comp (D.good i y h).continuousAt)

theorem write_at_finite (h : x ∈ D.U i) (z : ℂ) :
    ContinuousAt (write D i) (x,OnePoint.some z) := by
  have a := Topology.IsOpenEmbedding.id (X := X) |>.prodMap
    (OnePoint.isOpenEmbedding_coe (X := ℂ))
  exact (a.continuousAt_iff (g := write D i) (x := (x,z))).mp
    ((continuous_embed D).continuousAt.comp (D.inv i x z h).1)

end Projective

end
end ANNS.ChapterV.Affine
