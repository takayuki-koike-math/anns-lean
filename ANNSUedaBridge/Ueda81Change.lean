module

public import ANNSUedaBridge.Ueda81Ratio

/-! # ANNS IV.8.1. Compare arbitrary representatives of the same jet by a holomorphic unit. -/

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
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace SameJet

variable (e : A.SameJet B ι m)

include e in
theorem order (ho : A.Order m) : B.Order m := by
  intro i j x hx
  apply Ideal.Quotient.eq.mp
  rw [e.transition i j x hx.2,map_mul,e.germ_eq j x ⟨hx.1,hx.2.2⟩,
    e.germ_eq i x ⟨hx.1,hx.2.1⟩,← map_mul]
  exact Ideal.Quotient.eq.mpr (ho _ _ x ⟨hx.1,e.sub i hx.2.1,e.sub j hx.2.2⟩)

variable (h : interior C = ∅)

/-- On a common chart the ratio is between Cartier generators, not just jets. -/
def units (e : A.SameJet B ι m) (h : interior C = ∅) : Line.LiftCover A.domain C K where
  V := B.domain
  isOpen := B.isOpen
  covers := B.covers
  ι := ι
  sub := e.sub
  a i := (Cartier.global_ratio A.toCover B.toCover (ι i) i h).choose
  hol i := (Cartier.global_ratio A.toCover B.toCover (ι i) i h).choose_spec.1.mono
    (fun _ hx => ⟨e.sub i hx,hx⟩)
  ne i x hx := (Cartier.global_ratio A.toCover B.toCover (ι i) i h).choose_spec.2.1 x
    ⟨e.sub i hx,hx⟩

theorem factor (i : K) (x : X) (hx : x ∈ B.domain i) :
    germ A.toCover (ι i) x (e.sub i hx) =
      (e.units h).entry i x hx * germ B.toCover i x hx := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(B.isOpen i).mem_nhds hx] with y hy
  exact (Cartier.global_ratio A.toCover B.toCover (ι i) i h).choose_spec.2.2 y ⟨e.sub i hy,hy⟩

theorem reduction (e : A.SameJet B ι (n+1)) (i : K) (x : X) (hx : x ∈ C ∩ B.domain i) :
    Ideal.Quotient.mk (ideal C x ^ (n+1)) ((e.units h).entry i x hx.2) = 1 :=
  (jet_iff_ratio h (A := A) (B := B) (i := ι i) (j := i) (e.sub i hx.2)
    hx _ (e.factor h i x hx.2) n).mp (e.jet i x hx)

end SameJet

end System

end
end ANNS.ChapterIV.SmoothCurve
