module

public import ANNSUeda.CartierUnit

/-! # ANNS IV.8.13. Holomorphic line atlases and frames on a common neighbourhood. -/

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

variable {J K L : Type} {Ω Ψ : Set X}
  {A : System C J Ω} {B : System C K Ψ}

/-- Holomorphic transition functions. The convention is eⱼ = gᵢⱼ eᵢ,
so a section has components aᵢ = gᵢⱼ aⱼ. -/
structure Line (U : J → Set X) where
  isOpen : ∀ i, IsOpen (U i)
  g : J → J → X → ℂ
  hol : ∀ i j, ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (g i j) (U i ∩ U j)
  ne : ∀ i j x, x ∈ U i ∩ U j → g i j x ≠ 0
  law : ∀ i j k x, x ∈ U i ∩ U j ∩ U k → g i j x * g j k x = g i k x

namespace Line
variable {U : J → Set X} (P Q : Line U)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem diagonal (i : J) (x : X) (hx : x ∈ U i) : P.g i i x = 1 :=
  mul_left_cancel₀ (P.ne i i x ⟨hx,hx⟩)
    ((P.law i i i x ⟨⟨hx,hx⟩,hx⟩).trans (mul_one _).symm)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem symm (i j : J) (x : X) (hx : x ∈ U i ∩ U j) :
    P.g i j x * P.g j i x = 1 :=
  (P.law i j i x ⟨hx,hx.1⟩).trans (P.diagonal i x hx.1)

def tensorDual : Line U where
  isOpen := P.isOpen
  g i j x := P.g i j x / Q.g i j x
  hol i j := Cartier.hol_div (P.hol i j) (Q.hol i j) (Q.ne i j)
  ne i j x h := div_ne_zero (P.ne i j x h) (Q.ne i j x h)
  law i j k x h := by rw [div_mul_div_comm,P.law i j k x h,Q.law i j k x h]

/-- A single nowhere vanishing section on V, represented in all of
the original frames. -/
structure Frame (V : Set X) where
  a : J → X → ℂ
  hol : ∀ i, ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (a i) (U i ∩ V)
  ne : ∀ i x, x ∈ U i ∩ V → a i x ≠ 0
  eqn : ∀ i j x, x ∈ U i ∩ U j ∩ V → a i x = P.g i j x * a j x

def TrivialNear (C : Set X) : Prop :=
  ∃ V, IsOpen V ∧ C ⊆ V ∧ V ⊆ ⋃ i,U i ∧ Nonempty (P.Frame V)

/-- A frame given on a refinement. -/
structure Refined (C : Set X) (K : Type) where
  V : K → Set X
  isOpen : ∀ i, IsOpen (V i)
  covers : C ⊆ ⋃ i,V i
  ι : K → J
  sub : ∀ i,V i ⊆ U (ι i)
  a : K → X → ℂ
  hol : ∀ i, ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (a i) (V i)
  ne : ∀ i x,x ∈ V i → a i x ≠ 0
  eqn : ∀ i j x,x ∈ V i ∩ V j → a i x = P.g (ι i) (ι j) x * a j x

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem Refined.trivial {P : Line U} (R : P.Refined C K) : P.TrivialNear C := by
  classical
  let W := ⋃ i, R.V i
  have m : ∀ x ∈ W,∃ i,x ∈ R.V i := fun _ hx => mem_iUnion.mp hx
  choose pick hp using m
  let b := fun i x => if h : x ∈ W then
    P.g i (R.ι (pick x h)) x * R.a (pick x h) x else 0
  have h : ∀ i k x,x ∈ U i → x ∈ R.V k →
      b i x = P.g i (R.ι k) x * R.a k x := by
    intro i k x hx hk
    have hw : x ∈ W := mem_iUnion.mpr ⟨k,hk⟩
    dsimp only [b]
    rw [dite_eq_left hw,R.eqn _ k x ⟨hp x hw,hk⟩,← mul_assoc,
      P.law _ _ _ x ⟨⟨hx,R.sub _ (hp x hw)⟩,R.sub k hk⟩]
  refine ⟨W,isOpen_iUnion R.isOpen,R.covers,?_,⟨b,?_,?_,?_⟩⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨_,R.sub _ (hp x hx)⟩
  · intro i x hx
    let k := pick x hx.2
    have hn := ((P.isOpen i).inter (R.isOpen k)).mem_nhds
      (show x ∈ U i ∩ R.V k from ⟨hx.1,hp x hx.2⟩)
    have hg := (P.hol i (R.ι k)).mono
      (show U i ∩ R.V k ⊆ U i ∩ U (R.ι k) from inter_subset_inter_right _ (R.sub k))
    have ha := (hg.mul ((R.hol k).mono inter_subset_right)).contMDiffAt hn
    apply ContMDiffAt.contMDiffWithinAt
    apply ha.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact h _ _ _ hy.1 hy.2
  · intro i x hx
    have hv := hp x hx.2
    rw [h i _ _ hx.1 hv]
    exact mul_ne_zero (P.ne _ _ x ⟨hx.1,R.sub _ hv⟩) (R.ne _ _ hv)
  · intro i j x hx
    have hv := hp x hx.2
    rw [h i _ _ hx.1.1 hv,h j _ _ hx.1.2 hv,← mul_assoc,P.law i j _ x ⟨hx.1,R.sub _ hv⟩]

end Line

end
end ANNS.ChapterIV.SmoothCurve
