module

public import ANNS.ChapterIII.SerreGlobalDualRestriction
public import ANNS.ChapterIII.ZeroDbarForms
public import ANNS.ChapterIII.DolbeaultCompactSupports

/-! # ANNS III.2.132. Vanishing on an exhaustion implies convergence in the full jet topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open ANNS.SmoothFunctions
variable {p q : ℕ}

def VanishesOn (v : P.Form ⊤ p q) (K : Set X) : Prop :=
  ∀ a : P.Display, ∀ x ∈ a.base, x ∈ K → ∀ i, Form.point v a x i = 0

theorem jetMap_vanish (v : C.Global p q) {K : Set X} (h : VanishesOn (C.readForm p q v) K)
    (j : C.I) (i : Fin r) (J : Index p (C.chart j).dim) (H' : Index q (C.chart j).dim)
    {z : H (C.chart j).dim} (hz : z ∈ (C.chart j).domain)
    (hm : (C.chart j).e.symm z ∈ K) :
    (C.jetMap p q v j i J H').val z = 0 := by
  let a := C.chart j
  let w := C.readForm p q v
  change (readCoeff J H' (w.val ⟨a,le_top⟩ i)).val z = 0
  rw [eval_read]
  have he := h a _ (a.from_domain hz) hm i
  rw [Form.point_eq _ _ le_top (a.from_domain hz)] at he
  change evaluate a.domain (a.e (a.e.symm z)) (w.val ⟨a,le_top⟩ i) = 0 at he
  rw [a.e.right_inv hz.1] at he
  rw [he,map_zero]

variable (L : CompactExhaustion X)

theorem escaping_tendsto (v : ℕ → C.Global p q)
    (h : ∀ m, VanishesOn (C.readForm p q (v m)) (L m)) : Tendsto v atTop (𝓝 0) := by
  rw [(C.induced p q).tendsto_nhds_iff, map_zero]
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro J
  apply tendsto_pi_nhds.mpr
  intro H'
  let a := C.chart j
  let K := openCompactCover a.domain.isOpen
  let f (m : ℕ) : Space a.domain.isOpen K := C.jetMap p q (v m) j i J H'
  change Tendsto f atTop (𝓝 0)
  rw [(fullJet_isInducing a.domain.isOpen K).tendsto_nhds_iff]
  apply tendsto_pi_nhds.mpr
  intro s
  obtain ⟨N,hN⟩ := L.exists_superset_of_isCompact (carrier_compact (P := P) ⟨a,le_top⟩
    (K.compact s.1) (K.subset s.1))
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  apply ContinuousMap.ext
  intro y
  have hy : y.val ∈ a.domain := K.subset _ y.property
  have hmy : (L m : Set X) ∈ 𝓝 (a.e.symm y.val) :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp
      (L.subset_interior_succ N (hN ⟨_,y.property,rfl⟩))) (L.subset hm)
  have he : (f m).val =ᶠ[𝓝[(a.domain : Set _)] y.val]
      (0 : Space a.domain.isOpen K).val := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((a.e.continuousAt_symm hy.1).preimage_mem_nhds hmy)]
      with z hz hzm
    exact jetMap_vanish C (v m) (h m) j i J H' hz hzm
  exact he.iteratedFDerivWithin_eq (𝕜 := ℝ)
    (jetMap_vanish C (v m) (h m) j i J H' hy (mem_of_mem_nhds hmy)) s.2

theorem dual_carrier (T : StrongDual ℂ (C.Global p q)) :
    ∃ N : ℕ, ∀ v : C.Global p q, VanishesOn (C.readForm p q v) (L N) → T v = 0 := by
  by_contra! hn
  choose f hf e using hn
  let g (m : ℕ) := (T (f m))⁻¹ • f m
  have h (m : ℕ) : VanishesOn (C.readForm p q (g m)) (L m) := by
    intro a x hx hy i
    unfold g
    rw [map_smul,Form.point_smul,hf m a x hx hy i,smul_zero]
  have u := (T.continuous.tendsto 0).comp (escaping_tendsto C L g h)
  have he : (T ∘ g) = fun _ => (1:ℂ) := by
    funext m
    simp only [comp_apply,g,map_smul,smul_eq_mul,inv_mul_cancel₀ (e m)]
  rw [he,map_zero] at u
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds u)

end ANNS.ChapterIII.SupportDuality

