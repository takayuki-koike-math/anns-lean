module

public import ANNSUedaBridge.JetLiftRepresent

/-! # ANNS IV.8.3. The shift in order by cancellation of the Cartier generator. -/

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

variable {J K : Type} {Ω Ψ : Set X} {m n : ℕ}
variable {A : System C J Ω} {B : System C K Ψ}
namespace System

variable [T2Space X] (A) (h : interior C = ∅)

theorem comparison_relation (i j : J) (x : X) (hx : x ∈ A.domain i ∩ A.domain j) :
    germ A.toCover i x hx.1 = (A.ueda h).coefficient i j x hx *
      (scalar x (A.transition i j x) * germ A.toCover j x hx.2) := by
  have e := A.pGerm_eq h i j x hx
  rw [mul_assoc,sub_mul,one_mul] at e
  exact sub_right_inj.mp e

/-- Replacing defining functions by unit multiples gives exactly one order of shift. -/
theorem glues_iff_order (L : Line.LiftCover A.domain C K) (B : System C K Ψ)
    (hd : ∀ i x, x ∈ L.V i ↔ x ∈ B.domain i)
    (ht : ∀ i j x, x ∈ B.domain i ∩ B.domain j →
      B.transition i j x = A.transition (L.ι i) (L.ι j) x)
    (hf : ∀ i x, x ∈ L.V i → A.coord (L.ι i) x = L.a i x * B.coord i x) :
    L.Glues (A.ueda h) n ↔ B.Order (n+1) := by
  have he (i : K) (x : X) (hi : x ∈ L.V i) :
      germ A.toCover (L.ι i) x (L.sub i hi) =
        L.entry i x hi * germ B.toCover i x ((hd i x).mp hi) := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards [(L.isOpen i).mem_nhds hi] with y hy using hf i y hy
  have eq (i j : K) (x : X) (hx : x ∈ C ∩ (L.V i ∩ L.V j)) :
      let g := (A.ueda h).coefficient (L.ι i) (L.ι j) x ⟨L.sub i hx.2.1,L.sub j hx.2.2⟩
      L.entry i x hx.2.1 - g * L.entry j x hx.2.2 ∈ ideal C x ^ (n+1) ↔
        scalar x (B.transition i j x) * germ B.toCover j x ((hd j x).mp hx.2.2) -
          germ B.toCover i x ((hd i x).mp hx.2.1) ∈ ideal C x ^ (n+1+1) := by
    intro g
    have hi := (hd i x).mp hx.2.1
    have hj := (hd j x).mp hx.2.2
    let v := germ B.toCover i x hi
    let w := germ B.toCover j x hj
    let b := L.entry j x hx.2.2
    let P := A.ueda h
    have hg : IsUnit g :=
      (Line.unitGerm _ ((P.isOpen _).inter (P.isOpen _)) _ (P.hol (L.ι i) (L.ι j))
        (P.ne _ _) x ⟨L.sub i hx.2.1,L.sub j hx.2.2⟩).isUnit
    have hb : IsUnit (g*b) := hg.mul (L.entry_unit _ _ _)
    have ee : (L.entry i x hx.2.1 - g*b) * v =
        g*b * (scalar x (B.transition i j x) * w - v) := by
      rw [ht i j x ⟨hi,hj⟩,sub_mul,mul_sub,← he i x hx.2.1,
        A.comparison_relation h _ _ x ⟨L.sub i hx.2.1,L.sub j hx.2.2⟩,he j x hx.2.2]
      change g * (_ * (b * w)) - _ = _
      ring
    rw [← mul_generator_mem_power_succ_iff _ v (B.generates i x ⟨hx.1,hi⟩)
      (cancel_germ h _ _ _ _) _ (n+1)]
    change (L.entry i x hx.2.1 - g*b) * v ∈ ideal C x ^ (n+1+1) ↔ _
    rw [ee]
    refine ⟨fun hmem => ?_,Ideal.mul_mem_left _ _⟩
    obtain ⟨c,hc⟩ := IsUnit.exists_left_inv hb
    simpa only [← mul_assoc,hc,one_mul] using Ideal.mul_mem_left _ c hmem
  exact ⟨fun h i j x hx => (eq i j x
    ⟨hx.1,(hd i x).mpr hx.2.1,(hd j x).mpr hx.2.2⟩).mp
        (h i j x ⟨hx.1,(hd i x).mpr hx.2.1,(hd j x).mpr hx.2.2⟩),
    fun h i j x hx => (eq i j x hx).mpr (h i j x
      ⟨hx.1,(hd i x).mp hx.2.1,(hd j x).mp hx.2.2⟩)⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
