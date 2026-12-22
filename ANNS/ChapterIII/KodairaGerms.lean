module

public import ANNS.ChapterIII.KodairaCoefficient

/-! # ANNS III.2.136. The restriction to prescribed germs at finitely many points, in a line frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation HolBundle.Presentation.Hodge ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas DefiningIdeal
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} (L : HolBundle.Object A r) (J : DefiningIdeal A.object)


open QuotientCoherence (germAt germAt_res)

variable (M : HolBundle.Object A 1) [T1Space X] [Finite ι] (p : ι → X)
    (hi : Function.Injective p) (W : ι → Opens X) (e : ∀ i,M.data.Frame (W i))
    (hp : ∀ i,p i ∈ W i)

include hi in
theorem interpolate_germs (hs : J.support ⊆ Set.range p)
    (h₁ : H1Zero (J.tensorWith M.sheaf)) (a : ∀ i,LocalRing A.object (p i)) :
    ∃ t : sec M.sheaf ⊤, ∀ i,coefficient M (e i) (hp i) t 0 - a i ∈ J.atPoint (p i) := by
  choose V hx f hf using fun i => A.object.space.presheaf.exists_germ_eq (x := p i) (a i)
  let D : ι → Opens X := fun i => V i ⊓ W i
  let g : ∀ i,A.Ring (D i) := fun i =>
    A.object.space.presheaf.map (homOfLE (show D i ≤ V i from inf_le_left)).op (f i)
  let w : ∀ i,sec M.sheaf (D i) := fun i => ((e i).coord inf_le_right).symm (fun _ => g i)
  let _ : T1Space A.object.space := (inferInstance : T1Space X)
  obtain ⟨t,ht⟩ := interpolate J M.sheaf p hi D (fun i => ⟨hx i,hp i⟩) hs
    (Nadel.flat_coefficients M.data) h₁ w
  refine ⟨t, fun i => ?_⟩
  obtain ⟨B,k,h,u,hu⟩ := ht i
  have h' := coordinate_congr M J (e i) (k.trans inf_le_right) h t _ u hu 0
  have he : readSection M (e i) inf_le_right (w i) 0 = g i :=
    congrFun (((e i).coord inf_le_right).apply_symm_apply (fun _ => g i)) 0
  rw [read_res M (e i) (show D i ≤ W i from inf_le_right) k,he] at h'
  have ha : germAt A.object h (resR (X := A.object.space.toRingedSpace) (T := D i)
      (D := B) k (g i)) = a i := by
    refine (germAt_res (R := A.object) k h (g i)).trans ?_
    exact (germAt_res (R := A.object) (show D i ≤ V i from inf_le_left) (k h) (f i)).trans (hf i)
  rw [ha] at h'
  exact h'
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
