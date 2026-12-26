module

public import ANNSUedaBridge.Koike410PEscape

/-! # ANNS V.4.10. Local trivializations and transition formulas on the entire projective fibre -/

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

theorem read_continuous [T2Space Y] {p : Total D} (h : base D p ∈ D.U i) :
    ContinuousAt (read D i) p := by
  rcases dichotomy D p with ⟨y,rfl⟩|e
  · exact read_at_finite h
  exact e ▸ read_at_infinity h

theorem write_continuous [T2Space X] (h : x ∈ D.U i) (z : OnePoint ℂ) :
    ContinuousAt (write D i) (x,z) := by
  induction z using OnePoint.rec with
  | infty => exact write_at_infinity h
  | coe z => exact write_at_finite h z

def trivialization [T2Space X] [T2Space Y] (D : Presentation B J L) (i : J) :
    OpenPartialHomeomorph (Total D) (X × OnePoint ℂ) where
  toFun := read D i
  invFun := write D i
  source := base D ⁻¹' (D.U i : Set X)
  target := (D.U i : Set X) ×ˢ univ
  map_source' _ h := ⟨h,trivial⟩
  map_target' := by
    rintro ⟨x,z⟩ ⟨h,_⟩
    change x ∈ D.U i at h
    change base D (write D i (x,z)) ∈ D.U i
    rwa [base_write h]
  left_inv' p h := write_read p h
  right_inv' p h := read_write h.1 p.2
  open_source := (D.U i).isOpen.preimage (continuous_base D)
  open_target := (D.U i).isOpen.prod isOpen_univ
  continuousOn_toFun _ h := (read_continuous h).continuousWithinAt
  continuousOn_invFun p h := (write_continuous h.1 p.2).continuousWithinAt

abbrev slope (D : Presentation B J L) (i j : J) (x : X) : ℂ :=
  coeff (L := L) (D.d i) (D.d j) x

theorem transition (hi : x ∈ D.U i) (hj : x ∈ D.U j) (z : OnePoint ℂ) :
    read D i (write D j (x,z)) =
      (x,z.map (fun w => slope D i j x * w + D.a i j x)) := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [write_finite,read_embed,D.change i j _ (by rwa [D.proj j x z hj])
      (by rwa [D.proj j x z hj]),D.proj j x z hj,D.coord j x z hj]
    rfl

end Projective

end
end ANNS.ChapterV.Affine
