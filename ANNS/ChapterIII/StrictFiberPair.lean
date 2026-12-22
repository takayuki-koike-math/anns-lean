module

public import ANNS.ChapterIII.StrictFiberBlock

/-! # ANNS III.2.71–72. Joining two morphisms with images in an open block -/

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

variable (b : Block Ω Δ U)

theorem Block.equal (h : IsComplexSpace S) {f g : S ⟶ model U}
    (hl : f ≫ b.fst = g ≫ b.fst) (hr : f ≫ b.snd = g ≫ b.snd) : f = g := by
  apply morphism_ext _ _ h.noetherian
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [← b.pull_fst,← pull_comp,← pull_comp,hl]
  intro i
  rw [← b.pull_snd,← pull_comp,← pull_comp,hr]

def concat (u : Ω) (v : Δ) : H (m+r) := (Slice.blocks m r).symm (u.val,v.val)

theorem Block.concat_base (p : U) :
    concat (Ω := Ω) (Δ := Δ) (b.fst.val.base p) (b.snd.val.base p) = p.val := by
  unfold concat
  rw [b.fst_base,b.snd_base]
  exact (Slice.blocks m r).symm_apply_apply p.val

theorem Block.pair (h : IsComplexSpace S) (f : S ⟶ model Ω) (g : S ⟶ model Δ)
    (hp : ∀ x, concat (Ω := Ω) (Δ := Δ) (f.val.base x) (g.val.base x) ∈ U) :
    ∃ w : S ⟶ model U, w ≫ b.fst = f ∧ w ≫ b.snd = g := by
  let s : Fin (m+r) → Sections S.space ⊤ :=
    Fin.append (fun i => pull f (coord Ω i)) (fun i => pull g (coord Δ i))
  have ht (x : S.space) : tuple (R := S) s x ∈ U := by
    have he : tuple (R := S) s x = concat (Ω := Ω) (Δ := Δ) (f.val.base x) (g.val.base x) := by
      change _ = Fin.append _ _
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro i
        dsimp only [tuple,s]
        rw [Fin.append_left,Fin.append_left,base_coord f]
      intro i
      dsimp only [tuple,s]
      rw [Fin.append_right,Fin.append_right,base_coord g]
    rw [he]
    exact hp x
  obtain ⟨u,hu,_⟩ := Descent.exists_tuple h s ht
  refine ⟨u,morphism_ext _ _ h.noetherian ?_,morphism_ext _ _ h.noetherian ?_⟩
  · intro i
    rw [pull_comp,b.pull_fst,hu]
    exact Fin.append_left ..
  intro i
  rw [pull_comp,b.pull_snd,hu]
  exact Fin.append_right ..

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
