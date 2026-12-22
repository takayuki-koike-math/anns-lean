module

public import ANNSUeda.PreparedSystem
public import ANNSUeda.Foliation

/-! # ANNS IV.8.13. Passing independent finite orders to Ueda's convergence theorem. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


namespace Prepared

variable {J K : Type} [T2Space X] [Fintype J]
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) {Ω : Set X}

def finiteSystem {m : ℕ} (E : ExtensionData P) {B : System P.Z K Ω} {ι : K → J}
    (h : (start P E).Matches B ι) (ho : B.Order m) : Formal.FiniteSystem P m K where
  domain := B.domain
  isOpen := B.isOpen
  source := ι
  subordinate i := (h.sub i).trans (E.sub (ι i))
  covers := B.covers
  coord := B.coord
  holomorphic := B.holomorphic
  vanishes i x hx := (B.zero_iff i x hx.2).mpr hx.1
  firstOrder := h.first
  order i j p := by
    have hm : B.transition i j p = P.T (ι i) (ι j)
        (refinedStalkPoint P.Z P.V B.domain ι
          (fun k => (h.sub k).trans (E.sub (ι k))) i j p) 0 0 := by
      rw [h.transition i j p p.property.2]
      exact congrArg (fun q : Matrix (Fin 1) (Fin 1) ℂ => q 0 0)
        (E.agrees (ι i) (ι j) (refinedStalkPoint P.Z P.V B.domain ι
          (fun k => (h.sub k).trans (E.sub (ι k))) i j p) ⟨h.sub i p.property.2.1,h.sub j p.property.2.2⟩)
    rw [← hm]
    exact ho i j p p.property

theorem infinite (hs : Smooth P.Z) (hi : InfiniteType P.Z) (ha : ∀ W,P.admissible W) :
    P.InfiniteType := by
  obtain ⟨E⟩ := extension P
  have hw := (System.infinite_iff hs P.hZ (start_order P E)).mpr hi
  intro n
  obtain ⟨K,Ω,B,ι,hmatch,hb⟩ := hw (n+1)
  exact ⟨(finiteSystem P E hmatch hb).toRaw ha⟩

theorem analytic (hs : Smooth P.Z) (hi : InfiniteType P.Z) (ha : ∀ W,P.admissible W)
    (h : Main.SmallDivisorControl P.K P.D) :
    Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z := by
  obtain ⟨L⟩ := P.linearize (infinite P hs hi ha) h
  exact L.hasFiniteFlatDefiningSystem

end Prepared

end
end ANNS.ChapterIV.SmoothCurve
