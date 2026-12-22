module

public import ANNS.ChapterIII.FiberLaurentTails

/-! # ANNS III.2.206. Holomorphic Laurent primitives on a relatively compact shrinking -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2240000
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
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {ρ : ℝ} {Q : Shrink U}

theorem CoefficientsVanish.primitives (h : CoefficientsVanish B a A F₁)
    (hf : Pairwise B U A F₁) (r : Radial A) :
    ∃ b : ℤ → I → X → ℂ, (∀ n, Hol B U (b n)) ∧
      (∀ n, equationAt a n (coefficients A F₁ n) (b n)) ∧
        (0 ∈ A → ∀ n : ℕ, b (.negSucc n) = 0) := by
  have k (n : ℤ) : ∃ f : I → X → ℂ, Hol B U f ∧
      equationAt a n (coefficients A F₁ n) f ∧ (0 ∈ A → n < 0 → f = 0) := by
    by_cases p : 0 ∈ A ∧ n < 0
    · refine ⟨0,fun _ _ _ => analyticAt_const,?_,fun _ _ => rfl⟩
      intro i j x hi hj
      simp only [coefficients,Pi.zero_apply,mul_zero,sub_zero,r.negative (hf.fiber hi hj) p.1 p.2]
    obtain ⟨f,u,v⟩ := h n
    exact ⟨f,u,v,fun t z => (p ⟨t,z⟩).elim⟩
  choose b hb e z using k
  exact ⟨b,hb,e,fun t n => z (.negSucc n) t (by omega)⟩

theorem Shrink.Controlled.nonnegative_sum (h : Q.Controlled A δ b₀)
    (d : Rate.Data δ) (p : Inside A D (Rate.alpha δ)) (hb : ∀ n, Hol B U (b₀ n))
    (i : Q.Index) : ∃ f : X → ℂ → ℂ, ProductHol B (Q.patch i) D f ∧
      ∀ x ∈ Q.patch i, ∀ w ∈ D,
        HasSum (fun n : ℕ => b₀ n (Q.tag i) x * w^(n:ℤ)) (f x w) := by
  obtain ⟨f,hf,k⟩ := (h.positive p i).sum (B := B) d
    (fun n y hy => hb _ _ _ (Q.inside i hy)) (fun _ _ => analyticAt_id)
  have t := ProductHol.of_base D (B := B) (W := Q.patch i) (f := b₀ 0 (Q.tag i))
    (fun x hx => hb 0 _ x (Q.inside i hx))
  refine ⟨_,hf.add t,?_⟩
  intro x hx w hw
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zpow_zero,mul_one,add_sub_cancel_right]
  exact (k x hx w hw).congr_fun fun n => by simp only [id,zpow_natCast]

theorem Shrink.Controlled.negative_sum (h : Q.Controlled A δ b₀)
    (d : Rate.Data δ) (p : Inside A D (Rate.alpha δ)) (hb : ∀ n, Hol B U (b₀ n))
    (r : Radial A) (hz : 0 ∈ A → ∀ n : ℕ, b₀ (.negSucc n) = 0)
    (i : Q.Index) : ∃ f : X → ℂ → ℂ, ProductHol B (Q.patch i) D f ∧
      ∀ x ∈ Q.patch i, ∀ w ∈ D,
        HasSum (fun n : ℕ => b₀ (.negSucc n) (Q.tag i) x * w^(Int.negSucc n)) (f x w) := by
  by_cases z : 0 ∈ D
  · refine ⟨fun _ _ => 0,fun _ _ _ => analyticAt_const,?_⟩
    intro x hx w hw
    simp only [hz (p.1 z),Pi.zero_apply,zero_mul]
    exact hasSum_zero
  have hg : AnalyticOnNhd ℂ (Inv.inv : ℂ → ℂ) D :=
    fun w hw => analyticAt_id.inv (by change w ≠ 0;exact fun e => z (e ▸ hw))
  obtain ⟨f,hf,k⟩ := (h.negative r p z i).sum (B := B) d
    (fun n y hy => hb _ _ _ (Q.inside i hy)) hg
  refine ⟨f,hf,?_⟩
  intro x hx w hw
  exact (k x hx w hw).congr_fun fun n => by simp only [zpow_negSucc,inv_pow]

theorem Shrink.Controlled.somePatch (h : Q.Controlled A δ b₀)
    (d : Rate.Data δ) (p : Inside A D (Rate.alpha δ)) (hb : ∀ n, Hol B U (b₀ n))
    (r : Radial A) (hz : 0 ∈ A → ∀ n : ℕ, b₀ (.negSucc n) = 0) :
    SomePatch B U D b₀ := by
  intro x
  obtain ⟨i,hi⟩ := Q.member x
  obtain ⟨f,hf,l⟩ := h.nonnegative_sum d p hb i
  obtain ⟨g,hg,k⟩ := h.negative_sum d p hb r hz i
  refine ⟨Q.tag i,Q.patch i,hi,Q.inside i,_,hf.add hg,?_⟩
  intro y hy w hw
  rw [← ANNS.AnnularCauchy.indices.hasSum_iff]
  exact HasSum.sum (l y hy w hw) (k y hy w hw)

end ANNS.ChapterIII.FiberExpansion.Overlap
