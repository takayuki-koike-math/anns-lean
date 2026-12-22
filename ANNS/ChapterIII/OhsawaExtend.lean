module

public import ANNS.ChapterIII.OhsawaFrameIso

/-! # ANNS III.2.194. Multiply by a scalar cutoff and extend smooth (p,q)-forms by zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
variable {χ : X → ℝ} (d : A.RealCOn ∞ χ univ)
    (k : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0)

def multiplied (χ : X → ℝ) (v : L.data.Form U p q) : L.data.Values :=
  fun a x i => (χ x : ℂ) • Form.point v a x i

theorem smooth_complex (L : HolBundle.Object A 1) (d : A.RealCOn ∞ χ univ) :
    L.data.SmoothOn ⊤ (fun x => (χ x : ℂ)) :=
  fun a => Complex.ofRealCLM.contDiff.comp_contDiffOn (LineWeights.chart_smooth d a.val)

theorem eval_scalar_mul {m : ℕ} (D : Opens (H m)) (φ : Scalar D) (w : WithFrame.Local D)
    (z : H m) :
    Bidegree.evaluate D z (Connection.scalar D φ * w) = φ.val z • Bidegree.evaluate D z w := by
  rw [wedge_eval,scalar_eval,smul_mul_assoc,one_mul]

include d k in
theorem extend_values (v : L.data.Form U p q) : L.data.SmoothValues ⊤ p q (multiplied χ v) where
  degree a x hx _ i := by
    by_cases e : x ∈ U
    · exact type_smul _ (Form.point_degree v a hx e i)
    rw [multiplied,(k x e).self_of_nhds,Complex.ofReal_zero,zero_smul]
    exact type_zero
  transform a b x ha hb _ i := by
    by_cases e : x ∈ U
    · simp only [multiplied,Form.point_change v a b ha hb e,Finset.smul_sum,map_smul]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    simp [(k x e).self_of_nhds,multiplied]
  smooth a i z hz _ := by
    by_cases e : a.e.symm z ∈ U
    · let c : L.data.Inside ⊤ := ⟨a.cut U,le_top⟩
      let g := smooth_complex L d
      have ht : z ∈ (a.cut U).domain := ⟨hz.1,a.from_domain hz,e⟩
      refine ⟨(a.cut U).domain,Connection.scalar (a.cut U).domain (g.read c) *
        v.val ⟨a.cut U,a.cut_in U⟩ i,ht,?_⟩
      filter_upwards [(a.cut U).domain.isOpen.eventually_mem ht] with y hy
      rw [multiplied,Form.point_column v a i hy]
      refine Eq.trans ?_ (eval_scalar_mul c.val.domain (g.read c)
        (v.val ⟨a.cut U,a.cut_in U⟩ i) y).symm
      rw [g.read_eq c hy]
      rfl
    refine ⟨a.domain,0,hz,?_⟩
    filter_upwards [(a.e.continuousAt_symm hz.1).eventually (k _ e)] with y hy
    simp [multiplied,hy]

def cut (d : A.RealCOn ∞ χ univ) (k : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, χ y = 0)
    (v : L.data.Form U p q) : L.data.Form ⊤ p q :=
  (extend_values d k v).assemble.exists.choose

theorem cut_point (v : L.data.Form U p q) (a : L.data.Display) (hx : x ∈ a.base) (i : Fin 1) :
    Form.point (cut d k v) a x i = (χ x : ℂ) • Form.point v a x i :=
  (extend_values d k v).assemble.exists.choose_spec a x hx trivial i

end ANNS.ChapterIII.Ohsawa


