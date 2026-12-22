module

public import ANNS.ChapterIII.CupLeibniz

/-! # ANNS III.2, (202)–(203). Bilinearity over the integers and invariance under both boundary relations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Function
open scoped Simplicial BigOperators Classical
namespace ANNS.ChapterIII.IntersectionCup

open ANNS.Integral.SimplicialCochains

variable {n m p q r : ℕ}

universe u v
variable {X Y : SSet.{u}} {F : Type v} [Ring F]

open ANNS.Integral.NonnegativeCohomology (cycles boundary boundaries classOf)


abbrev Z (X : SSet.{u}) (F : Type v) [Ring F] := cycles (C:=Cochain X F) (differential X F)
abbrev B (X : SSet.{u}) (F : Type v) [Ring F] :=
  boundaries (C:=Cochain X F) (differential X F) (differential_square X F)

def multiply (e : p+q=n) : Cochain X F p →ₗ[ℤ] Cochain X F q →ₗ[ℤ] Cochain X F n :=
  LinearMap.mk₂ ℤ (aw e)
    (fun _ _ _ => funext fun _ => add_mul _ _ _)
    (fun z _ _ => funext fun _ => smul_mul_assoc z (_:F) _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun z _ _ => funext fun _ => mul_smul_comm z (_:F) _)

theorem aw_closed (e : p+q=n) (f : Z X F p) (g : Z X F q) :
    differential X F n (aw e f.val g.val) = 0 := by
  rw [leibniz]
  have hf : differential X F p f.val = 0 := f.property
  have hg : differential X F q g.val = 0 := g.property
  rw [hf,hg]
  funext s
  simp [aw]

def multiplyZ (e : p+q=n) : Z X F p →ₗ[ℤ] Z X F q →ₗ[ℤ] Z X F n :=
  LinearMap.mk₂ ℤ (fun f g => ⟨aw e f.val g.val,aw_closed e f g⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => add_mul _ _ _))
    (fun z _ _ => Subtype.ext (funext fun _ => smul_mul_assoc z (_:F) _))
    (fun _ _ _ => Subtype.ext (funext fun _ => mul_add _ _ _))
    (fun z _ _ => Subtype.ext (funext fun _ => mul_smul_comm z (_:F) _))

theorem left_boundary (e : p+q=n) (f : Z X F p) (g : Z X F q) (h : f ∈ B X F p) :
    multiplyZ e f g ∈ B X F n := by
  cases p with
  | zero =>
    have h0 : f = 0 := (Submodule.mem_bot ℤ).mp h
    rw [h0,map_zero,LinearMap.zero_apply]
    exact zero_mem _
  | succ p =>
    obtain ⟨v,rfl⟩ := h
    cases n with
    | zero => omega
    | succ m =>
      have j : p+q=m := by omega
      refine ⟨aw j v g.val,Subtype.ext ?_⟩
      change differential X F m _ = aw e _ _
      rw [leibniz,(show differential X F q g.val = 0 from g.property)]
      funext s
      simp only [aw,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,mul_zero,smul_zero,add_zero]
      rfl

theorem right_boundary (e : p+q=n) (f : Z X F p) (g : Z X F q) (h : g ∈ B X F q) :
    multiplyZ e f g ∈ B X F n := by
  cases q with
  | zero =>
    rw [(show g = 0 from (Submodule.mem_bot ℤ).mp h),map_zero]
    exact zero_mem _
  | succ q =>
    obtain ⟨v,rfl⟩ := h
    cases n with
    | zero => omega
    | succ m =>
      have j : p+q=m := by omega
      refine ⟨(-1:ℤ)^p • aw j f.val v,Subtype.ext ?_⟩
      change differential X F m _ = aw e _ _
      have e₁ : aw (show p+1+q=m+1 by omega) (0:Cochain X F (p+1)) v = 0 := by
        funext s
        simp [aw]
      rw [map_smul,leibniz,(show differential X F p f.val = 0 from f.property),e₁,
        zero_add,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]
      rfl

end ANNS.ChapterIII.IntersectionCup
