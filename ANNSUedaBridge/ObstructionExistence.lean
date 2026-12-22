module

public import ANNSUedaBridge.ObstructionGlue

/-! # ANNS IV.6.8. Local existence of lifts and the converse vanishing implication. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

open InfinitesimalLayer
variable {s : P.JetSection C n}

namespace Presentation
variable {I K : Type} (L : Presentation s I) (M : Presentation s K)

theorem zero_of_lifts (hc : C ⊆ ⋃ i,U i) (h : s.Lifts) : L.obs = 0 := by
  obtain ⟨t,ht,rfl⟩ := h
  have hu : iSup (P.patches C) = ⊤ :=
    top_unique (fun p _ => Opens.mem_iSup.mpr (P.covers_patches hc p))
  let G : Presentation (t.cut (Nat.le_succ n)) J :=
    ⟨P.patches C,hu,fun i => ⟨i,le_rfl,(ht i).unit,fun _ => rfl⟩⟩
  rw [L.independent G]
  apply G.cycle.zero_iff.mpr
  refine ⟨fun _ => 0,?_⟩
  intro i j p hi hj
  change (G.lift i).ratio (G.lift j) p hi hj - 1 = 0 - 0
  rw [sub_self,sub_eq_zero]
  apply ((ht i).map (evaluation C _ _ ⟨p,hi⟩)).mul_left_inj.mp
  rw [one_mul]
  exact ((G.lift i).ratio_at (G.lift j) p hi hj).trans (t.eqn i j p hi hj).symm

theorem zero_iff (hc : C ⊆ ⋃ i,U i) : L.obs = 0 ↔ s.Lifts :=
  ⟨L.lifts_of_zero,L.zero_of_lifts hc⟩

end Presentation

namespace LiftCover
variable (L : LiftCover U C I)

def region (i : I) : Opens C := Conormal.centerOpen C (L.V i) (L.isOpen i)

def chartUnit (i : I) (m : ℕ) : (S (L.region i) m)ˣ := by
  let F := family (L.region i) (L.V i) (L.isOpen i) (L.a i) (L.hol i) (L.ne i)
    (fun p => p.property)
  have he : IsUnit (F.jet m) := by
    apply jet_unit
    intro p
    exact ((((F.value p).isUnit).map (Ideal.Quotient.mk _)).map
      (pointValue C m p.val)).ne_zero
  exact he.unit

def present (hs : ∀ i x (h : x ∈ C ∩ L.V i), Ideal.Quotient.mk _ (L.entry i x h.2) =
    (s.part (L.ι i)).val ⟨⟨x,h.1⟩,L.sub i h.2⟩) : Presentation s I where
  domain := L.region
  total := by
    apply top_unique
    intro p _
    obtain ⟨i,hi⟩ := mem_iUnion.mp (L.covers p.property)
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  lift i := ⟨L.ι i,fun _ h => L.sub i h,L.chartUnit i (n+1),
    fun p => hs i _ ⟨p.val.property,p.property⟩⟩

end LiftCover
end Line

end
end ANNS.ChapterIV.SmoothCurve
