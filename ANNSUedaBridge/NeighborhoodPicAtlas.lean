module

public import ANNSUedaBridge.FormalLineClass

/-! # ANNS IV.6.9, IV.7.3. Line bundles represented on shrinking neighborhoods. -/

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

namespace AnalyticPicard

/-- One holomorphic line bundle on an open neighborhood of the entire center. -/
structure Atlas (C : Set X) where
  Index : Type
  domain : Index → Set X
  line : Line domain
  covers : C ⊆ ⋃ i, domain i

namespace Atlas
variable (A B D : Atlas C)

def ofLine {J : Type} {U : J → Set X} (L : Line U) (hc : C ⊆ ⋃ i, U i) : Atlas C :=
  ⟨J,U,L,hc⟩

def trivial (C : Set X) : Atlas C where
  Index := Unit
  domain _ := univ
  line := {
    isOpen _ := isOpen_univ
    g _ _ _ := 1
    hol _ _ := contMDiffOn_const
    ne _ _ _ _ := one_ne_zero
    law _ _ _ _ _ := one_mul _ }
  covers _ _ := mem_iUnion.mpr ⟨(),mem_univ _⟩

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem contains {p : X} (hp : p ∈ C) : ∃ i, p ∈ A.domain i :=
  mem_iUnion.mp (A.covers hp)

def tensor : Atlas C where
  Index := A.Index × B.Index
  domain i := A.domain i.1 ∩ B.domain i.2
  line := {
    isOpen i := (A.line.isOpen i.1).inter (B.line.isOpen i.2)
    g i j x := A.line.g i.1 j.1 x * B.line.g i.2 j.2 x
    hol i j := by
      apply ContMDiffOn.mul
      · exact (A.line.hol i.1 j.1).mono (fun _ h => ⟨h.1.1,h.2.1⟩)
      exact (B.line.hol i.2 j.2).mono (fun _ h => ⟨h.1.2,h.2.2⟩)
    ne _ _ x h := mul_ne_zero (A.line.ne _ _ x ⟨h.1.1,h.2.1⟩)
      (B.line.ne _ _ x ⟨h.1.2,h.2.2⟩)
    law i j k x h := by
      rw [mul_mul_mul_comm,A.line.law _ _ _ _ ⟨⟨h.1.1.1,h.1.2.1⟩,h.2.1⟩,
        B.line.law _ _ _ _ ⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩] }
  covers x hx := by
    obtain ⟨i,hi⟩ := A.contains hx
    obtain ⟨j,hj⟩ := B.contains hx
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩

def dual : Atlas C where
  Index := A.Index
  domain := A.domain
  line := {
    isOpen := A.line.isOpen
    g i j x := (A.line.g i j x)⁻¹
    hol i j := (A.line.hol i j).inv₀ (A.line.ne i j)
    ne _ _ x h := inv_ne_zero (A.line.ne _ _ x h)
    law i j k x h := by rw [← mul_inv,A.line.law _ _ _ _ h] }
  covers := A.covers

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
