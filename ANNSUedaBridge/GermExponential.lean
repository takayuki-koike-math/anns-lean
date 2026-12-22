module

public import ANNSUedaBridge.GermPost

/-! # ANNS IV.6.10. Postcomposition of sections and the exponential law. -/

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


open ANNS.ChapterIV.GermCohomology
namespace AnalyticGerm
variable {x : X} {D : Set X} {f : X → ℂ} {z : ℂ} {U : Opens C}

variable {a : ∀ p : U, Stalk p.val.val}

theorem post_coe (a : Stalk x) (g : ℂ → ℂ) (h : AnalyticAt ℂ g (eval x a)) :
    (post a g h).val = Filter.Germ.map g a.val := rfl

theorem value_raw (ho : IsOpen D) (hx : x ∈ D)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f D) :
    eval x (Main.scalarPointGerm D ho f hf x hx) = f x := rfl

theorem Regular.postcomp (ha : Regular Subtype.val a) (g : ℂ → ℂ)
    (h : ∀ p : U, AnalyticAt ℂ g (eval (X := X) p.val.val (a p))) :
    Regular (Subtype.val : C → X) (U := U) (fun p : U => post (x := p.val.val) (a p) g (h p)) := by
  intro p
  obtain ⟨D,ho,hp,f,hf,he⟩ := ha p
  have hx : AnalyticAt ℂ g (f p.val.val) := by
    have z := h p
    rw [he p hp,value_raw] at z
    exact z
  obtain ⟨W,hw,hw',hp'⟩ := mem_nhds_iff.mp
    ((hf.continuousOn.continuousAt (ho.mem_nhds hp)).eventually hx.eventually_analyticAt)
  let k : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (g ∘ f) (D ∩ W) :=
    fun y hy => (((show AnalyticAt ℂ g (f y) from hw hy.2).contDiffAt.contMDiffAt.comp y
      (hf.contMDiffAt (ho.mem_nhds hy.1)))).contMDiffWithinAt
  refine ⟨D ∩ W,ho.inter hw',⟨hp,hp'⟩,g ∘ f,k,?_⟩
  intro q hq
  apply Subtype.ext
  rw [post_coe, he q hq.1]
  rfl

def exp (a : Stalk x) : Stalk x := post a Complex.exp analyticAt_cexp

theorem exp_eval (a : Stalk x) : eval x (exp a) = Complex.exp (eval x a) :=
  post_eval a _ _

theorem exp_add (a b : Stalk x) : exp (a+b) = exp a * exp b := by
  obtain ⟨_,_,_,f,_,rfl⟩ := representative a
  obtain ⟨_,_,_,g,_,rfl⟩ := representative b
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall (fun y => Complex.exp_add (f y) (g y))

theorem exp_zero (x : X) : exp (0 : Stalk x) = 1 := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall (fun _ => Complex.exp_zero)

theorem exp_unit (a : Stalk x) : IsUnit (exp a) :=
  IsUnit.of_mul_eq_one (exp (-a)) (by rw [← exp_add,add_neg_cancel,exp_zero])

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
