module

public import ANNSUedaBridge.JetLiftComparison

/-! # ANNS IV.8.3. Dividing a defining function by a local lift of the frame. -/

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

variable (A) (L : Line.LiftCover A.domain C K)

def adjusted (i : K) (x : X) := A.coord (L.ι i) x / L.a i x

theorem adjusted_mul (i : K) (x : X) (hx : x ∈ L.V i) :
    A.coord (L.ι i) x = A.adjusted L i x * L.a i x :=
  (div_mul_cancel₀ _ (L.ne i x hx)).symm

theorem adjusted_hol (i : K) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (A.adjusted L i) (L.V i) :=
  Cartier.hol_div ((A.holomorphic _).mono (L.sub _)) (L.hol i) (L.ne i)

theorem adjusted_zero (i : K) (x : X) (hx : x ∈ L.V i) :
    A.adjusted L i x = 0 ↔ x ∈ C := by
  rw [← A.zero_iff _ x (L.sub i hx), A.adjusted_mul L i x hx,mul_eq_zero,
    or_iff_left (L.ne i x hx)]

def adjustedSystem : System C K (⋃ i,L.V i) where
  ambient_isOpen := isOpen_iUnion L.isOpen
  domain := L.V
  isOpen := L.isOpen
  subordinate := subset_iUnion L.V
  covers := L.covers
  coord := A.adjusted L
  holomorphic := A.adjusted_hol L
  zero_iff := A.adjusted_zero L
  generates i x hx := by
    apply generates_of_local_division A.toCover (L.ι i) (L.isOpen i) (A.adjusted_hol L i)
      (fun y hy => (A.adjusted_zero L i y hy.2).mpr hy.1)
      (p := x) ⟨hx.1,L.sub i hx.2,hx.2⟩ (L.isOpen i) hx.2 (L.hol i)
    filter_upwards [(L.isOpen i).mem_nhds hx.2] with y hy using A.adjusted_mul L i y hy
  transition i j := A.transition (L.ι i) (L.ι j)
  locally_constant i j := (A.locally_constant _ _).comp_continuous
    (continuous_inclusion (inter_subset_inter (L.sub i) (L.sub j)))
  unit_norm i j _ hx := A.unit_norm _ _ _ ⟨L.sub i hx.1,L.sub j hx.2⟩
  cocycle i j k _ hx := A.cocycle _ _ _ _ ⟨⟨L.sub i hx.1.1,L.sub j hx.1.2⟩,L.sub k hx.2⟩

variable [T2Space X] (h : interior C = ∅)

theorem adjusted_order (hg : L.Glues (A.ueda h) n) : (A.adjustedSystem L).Order (n+1) :=
  (A.glues_iff_order h L (A.adjustedSystem L) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ => rfl) (fun i x hx => (A.adjusted_mul L i x hx).trans (mul_comm _ _))).mp hg

end System

end
end ANNS.ChapterIV.SmoothCurve
