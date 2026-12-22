module

public import ANNS.ChapterIII.FiberPrimitiveRadius

/-! # ANNS III.2.207–208. Normal convergence of the series of coboundaries in (245) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

def edgeTerm (a : Edges U Torus) (t : ℕ → ℝ) (i j : I) (m : ℕ) (x : X) (w : ℂ) :=
  difference a m (t m) i j x * w ^ m

def series (a : Edges U Torus) (t : ℕ → ℝ) (i j : I) (x : X) (w : ℂ) :=
  ∑' m, edgeTerm a t i j m x w

theorem term_bound (a : Edges U Torus) (t : ℕ → ℝ) (m : ℕ)
    (hi : x ∈ U i) (hj : x ∈ U j) (hw : ‖w‖ ≤ R) :
    ‖edgeTerm a t i j m x w‖ ≤ |t m| * R ^ m := by
  rw [edgeTerm,norm_mul,norm_pow]
  exact mul_le_mul (difference_bound a m _ hi hj)
    (pow_le_pow_left₀ (norm_nonneg w) hw m) (by positivity) (abs_nonneg _)

theorem term_hol (B : Atlas X) (A : Opens ℂ) (a : Edges U Torus)
    (t : ℕ → ℝ) (i j : I) (m : ℕ) :
    ProductHol B (U i ⊓ U j) A (edgeTerm a t i j m) :=
  (ProductHol.of_base (B := B) (W := U i ⊓ U j) A (f := difference a m (t m) i j)
    (fun _ hx => difference_hol B a m _ hx.1 hx.2)).mul
    (ProductHol.of_fiber B _ (g := fun w => w ^ m) (fun _ _ => analyticAt_id.pow m))

theorem Admissible.normal (h : Admissible A t) (r : Radial A) (a : Edges U Torus) (i j : I) :
    Normal (U i ⊓ U j) A (edgeTerm a t i j) := by
  intro w hw
  obtain ⟨R,hR,k⟩ := (Overlap.Inside.full r).2.2 w hw
  rw [one_mul] at k
  refine ⟨A ⊓ Kazama.disc false R,⟨hw,Kazama.mem_disc.mpr ⟨k,by simp⟩⟩,
    inf_le_left,_,h R hR,?_⟩
  intro m x hx z hz
  exact term_bound a t m hx.1 hx.2 (Kazama.mem_disc.mp hz.2).1.le

theorem Admissible.sum (h : Admissible A t) (r : Radial A) (a : Edges U Torus)
    (hi : x ∈ U i) (hj : x ∈ U j) (hw : w ∈ A) :
    HasSum (fun m => edgeTerm a t i j m x w) (series a t i j x w) := by
  obtain ⟨V,p,_,M,hm,k⟩ := h.normal r a i j w hw
  exact (Summable.of_norm_bounded hm (fun m => k m x ⟨hi,hj⟩ w p)).hasSum

theorem Admissible.pairwise (h : Admissible A t) (r : Radial A)
    (B : Atlas X) (a : Edges U Torus) : Overlap.Pairwise B U A (series a t) :=
  fun i j => ((h.normal r a i j).sum (term_hol B A a t i j)).1

end ANNS.ChapterIII.FiberExpansion.Sharp
