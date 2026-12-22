module

public import ANNS.ChapterIII.FiberEdgeCocycle

/-! # ANNS III.2.207–208. Laurent recovery, coefficientwise solvability and forced positive coefficients -/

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

def extended (a : Edges U Torus) (t : ℕ → ℝ) : ℤ → I → I → X → ℂ
  | .ofNat m => difference a m (t m)
  | .negSucc _ => 0

theorem Admissible.zsum (h : Admissible A t) (r : Radial A) (a : Edges U Torus)
    (hi : x ∈ U i) (hj : x ∈ U j) (hw : w ∈ A) :
    HasSum (fun n : ℤ => extended a t n i j x * w ^ n) (series a t i j x w) := by
  rw [← ANNS.AnnularCauchy.indices.hasSum_iff,← add_zero (series a t i j x w)]
  apply HasSum.sum
  · refine (h.sum r a hi hj hw).congr_fun fun m => ?_
    change difference a m (t m) i j x * w ^ (m:ℤ) = _
    rw [zpow_natCast]
    rfl
  exact (show HasSum (fun _ : ℕ => (0:ℂ)) 0 from hasSum_zero).congr_fun (fun _ => zero_mul _)

theorem Admissible.extract (h : Admissible A t) (r : Radial A) (a : Edges U Torus)
    (n : ℤ) (hi : x ∈ U i) (hj : x ∈ U j) :
    Overlap.coefficients A (series a t) n i j x = extended a t n i j x := by
  have e : SeriesOn (baseRadius A) (series a t i j x) (fun m => extended a t m i j x) :=
    fun _ hw => h.zsum r a hi hj (r.circle r.base hw)
  exact e.recover r.base.1 n

theorem Admissible.solves (h : Admissible A t) (r : Radial A) (a : Edges U Torus) (m : ℕ) :
    Overlap.equationAt a m (Overlap.coefficients A (series a t) m) (primitive a m (t m)) :=
  fun i j x hi hj => (equation a m (t m) i j x hi hj).trans (h.extract r a m hi hj).symm

theorem Admissible.vanishing (h : Admissible A t) (r : Radial A) (B : Atlas X) (a : Edges U Torus) :
    Overlap.CoefficientsVanish B a A (series a t) := by
  rintro (m|m)
  · exact ⟨_,primitive_hol B a m (t m),h.solves r a m⟩
  refine ⟨0,fun _ _ _ => analyticAt_const,?_⟩
  intro i j x hi hj
  rw [h.extract r a _ hi hj]
  simp only [extended,Pi.zero_apply,mul_zero,sub_self]

variable [CompactSpace X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a) (hn : ¬ IsOfFinAddOrder (classOf hu a ha))

include hn in
theorem forced_coefficient (h : Admissible A t) (r : Radial A)
    {v : I → X → ℂ → ℂ} (s : Overlap.Solves B a A (series a t) v) (hm : 0 < m)
    (hi : x ∈ U i) : expand A (v i x) (m:ℤ) = primitive a m (t m) i x :=
  s.force hu ha (nonzero hn hm) r (primitive_hol B a m (t m)) (h.solves r a m) i x hi

end ANNS.ChapterIII.FiberExpansion.Sharp
