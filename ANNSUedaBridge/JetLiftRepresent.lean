module

public import ANNSUedaBridge.JetLiftDescent

/-! # ANNS IV.8.3. Lifting a frame locally to units on the surface. -/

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

variable {J K : Type} {U : J → Set X} {Ω Ψ : Set X} {m n : ℕ}
namespace Line
variable {P : Line U}

theorem JetSection.lifts (s : P.JetSection C n) (hs : s.Nonvanishing) (hc : C ⊆ ⋃ i, U i) :
    ∃ L : LiftCover U C C, ∀ i x (h : x ∈ C ∩ L.V i),
      Ideal.Quotient.mk _ (L.entry i x h.2) =
        (s.part (L.ι i)).val ⟨⟨x,h.1⟩,L.sub i h.2⟩ := by
  choose j hj using P.covers_patches hc
  let r (i : C) := ((s.part (j i)).exists_nearRepresentative ⟨i,hj i⟩).some
  let V (i : C) := ((r i).domain ∩ (r i).func ⁻¹' ({0} : Set ℂ)ᶜ) ∩ U (j i)
  have ho (i : C) : IsOpen (V i) :=
    ((r i).holomorphic.continuousOn.isOpen_inter_preimage (r i).isOpen
      isClosed_singleton.isOpen_compl).inter (P.isOpen (j i))
  have he (i : C) : i.val ∈ V i := by
    have a := hs (j i) ⟨i,hj i⟩
    have b := (r i).represents _ ⟨i.property,(r i).point_mem⟩
    change _ = (s.part (j i)).val ⟨i,hj i⟩ at b
    rw [← b] at a
    exact ⟨⟨(r i).point_mem,a⟩,hj i⟩
  let L : LiftCover U C C := {
    V := V
    isOpen := ho
    covers x hx := mem_iUnion.mpr ⟨⟨x,hx⟩,he _⟩
    ι := j
    sub _ := inter_subset_right
    a i := (r i).func
    hol i := (r i).holomorphic.mono (inter_subset_left.trans inter_subset_left)
    ne _ _ h := h.1.2 }
  exact ⟨L,fun i x h => (r i).represents x ⟨h.1,h.2.1.1⟩⟩

theorem jetTrivial_iff_lifts (hc : C ⊆ ⋃ i,U i) :
    P.JetTrivial C n ↔ ∃ L : LiftCover U C C, L.Glues P n := by
  refine ⟨?_,fun ⟨L,h⟩ => L.trivial h⟩
  rintro ⟨s,hs⟩
  obtain ⟨L,hl⟩ := s.lifts (s.nonvanishing hs) hc
  refine ⟨L,fun i j x h => Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul,hl i x ⟨h.1,h.2.1⟩,hl j x ⟨h.1,h.2.2⟩]
  exact s.eqn (L.ι i) (L.ι j) ⟨x,h.1⟩ (L.sub i h.2.1) (L.sub j h.2.2)

end Line

end
end ANNS.ChapterIV.SmoothCurve
