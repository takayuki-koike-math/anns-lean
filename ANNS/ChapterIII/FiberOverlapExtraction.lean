module

public import ANNS.ChapterIII.FiberOverlapEquation

/-! # ANNS III.2.206. Extracting exactly the Cech coboundary in the first fibre coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}

theorem inverse_series {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g A) (r : Radial A)
    {v : ℂ} (hv : ‖v⁻¹‖ = 1) :
    SeriesOn (baseRadius A) (fun w => g (v⁻¹*w))
      (fun n => v^(-n) * expand A g n) := by
  simpa only [inv_power] using (r.series hg r.base).rotate hv

theorem Cocycle.signed (h : Cocycle B a A F₁) (r : Radial A) (n : ℤ)
    (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    transition a i j x ^ (-n) * coefficients A F₁ n j k x -
      coefficients A F₁ n i k x + coefficients A F₁ n i j x = 0 := by
  have hjk := inverse_series (h.hol.fiber hj hk) r (inverse_norm a i j x)
  have hik := r.series (h.hol.fiber hi hk) r.base
  have hij := r.series (h.hol.fiber hi hj) r.base
  have e := ((hjk.sub hik).add hij).congr (g := fun _ => 0)
    fun w hw => h.eqn i j k x hi hj hk w (r.circle r.base hw)
  have z : SeriesOn (baseRadius A) (fun _ => 0) (fun _ => 0) := by
    intro w _
    simp only [zero_mul]
    exact hasSum_zero
  exact congrFun (e.unique z r.base.1) n

theorem Solves.coefficient (h : Solves B a A F₁ s) (r : Radial A) (n : ℤ) :
    equationAt a n (coefficients A F₁ n) (terms A s n) := by
  intro i j x hi hj
  have e := ((inverse_series ((h.1 j).fiber hj) r (inverse_norm a i j x)).sub
    (r.series ((h.1 i).fiber hi) r.base)).congr (g := F₁ i j x)
      fun w hw => h.2 i j x hi hj w (r.circle r.base hw)
  exact (e.recover r.base.1 n).symm

theorem Solves.vanish (h : Solves B a A F₁ s) (r : Radial A) :
    CoefficientsVanish B a A F₁ :=
  fun n => ⟨_,h.1.terms_hol r n,h.coefficient r n⟩

theorem Solves.force [CompactSpace X] [ConnectedSpace X]
    (hu : iSup U = ⊤) (ha : Closed a) (hn : n • classOf hu a ha ≠ 0)
    (h : Solves B a A F₁ s) (r : Radial A)
    (hf : Hol B U f) (e : equationAt a n (coefficients A F₁ n) f) :
    ∀ i x, x ∈ U i → terms A s n i x = f i x := by
  have d : classOf hu _ (closed_power ha (-n)) ≠ 0 := by
    rw [class_power hu ha,neg_smul,neg_ne_zero]
    exact hn
  refine primitive_unique hu (closed_power ha (-n)) d (h.1.terms_hol r n) hf ?_
  intro i j x hi hj
  rw [transition_power,h.coefficient r n i j x hi hj,e i j x hi hj]

theorem CoefficientsVanish.restrict (h : CoefficientsVanish B a A F₁)
    (hf : Pairwise B U A F₁) (r : Radial A) (p : Radial D) (d : D ≤ A) :
    CoefficientsVanish B a D F₁ := by
  intro n
  obtain ⟨b,hb,e⟩ := h n
  exact ⟨b,hb,fun i j x hi hj =>
    (e i j x hi hj).trans (hf.natural r p d n i j x hi hj).symm⟩

end ANNS.ChapterIII.FiberExpansion.Overlap
