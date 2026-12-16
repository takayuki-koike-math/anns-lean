module

public import Oka.MontelDisks

/-! Simultaneous finite approximation on every intersection of a smaller cover. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Compact
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X]
variable {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
open Stein Cech Montel
variable {A : Functions X} {q : ℕ}
variable {T : Type} [TopologicalSpace T]
variable (sm : Smooth A)
open scoped Pointwise



def Inside (Λ Ω : I → Opens X) : Prop :=
  ∀ i, closure (Λ i : Set X) ⊆ Ω i

theorem Inside.le (h : Inside Λ Ω) : Λ ≤ Ω := fun i _ hx => h i (subset_closure hx)

theorem Inside.area_subset (h : Inside Λ Ω) (t : Pick l n) :
    closure (Cech.area Λ ⊤ t : Set X) ⊆ Cech.area Ω ⊤ t := by
  suffices he : ∀ {V U : Opens X}, closure (V : Set X) ⊆ U →
      closure (Cech.area Λ V t : Set X) ⊆ Cech.area Ω U t from he (fun _ _ => trivial)
  induction t with
  | nil => intro V U e; exact e
  | skip t ih => exact ih
  | @take l i n t ih =>
    intro V U e
    apply ih (V := V ⊓ Λ i) (U := U ⊓ Ω i)
    intro x hx
    exact ⟨e (closure_mono inter_subset_left hx),h i (closure_mono inter_subset_right hx)⟩

def core (Λ Ω : I → Opens X) (t : Pick l n) : Set (area Ω ⊤ t) :=
  Subtype.val ⁻¹' closure (area Λ ⊤ t : Set X)

variable [CompactSpace X]

theorem Inside.compact (h : Inside Λ Ω) (t : Pick l n) : IsCompact (core Λ Ω t) := by
  apply (Cech.area Ω ⊤ t).isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
  have e : Subtype.val '' core Λ Ω t = closure (area Λ ⊤ t : Set X) :=
    Set.image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact h.area_subset t)
  exact (congrArg IsCompact e).mpr isClosed_closure.isCompact

include sm in
theorem near (h : Inside Λ Ω) {x : Hol A Ω ⊤ l n} (hx : limited A x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 (val A x), ∀ t, y t ∈ ballSet A (area Ω ⊤ t) →
      ∀ p ∈ core Λ Ω t, dist (val A x t p) (y t p) < ε := by
  apply eventually_all.mpr
  intro t
  have hy := Montel.uniform (sm _).some (h.compact t) (subset_closure (hx.val_mem t)) he
  filter_upwards [((continuous_apply t).tendsto (val A x)).eventually hy] with y h' hy'
  exact h' (subset_closure hy')

omit [CompactSpace X] in
theorem scale_limit (x : Hol A Ω U l n) {ε : ℝ} (he : 0 < ε)
    (hx : ∀ t p, ‖val A x t p‖ ≤ ε) : limited A (scale sm ε⁻¹ x) := by
  intro t p
  rw [val_scale,Pi.smul_apply,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr he).le]
  exact (mul_le_mul_of_nonneg_left (hx t p) (inv_pos.mpr he).le).trans_eq (inv_mul_cancel₀ he.ne')

include sm in
theorem nets (h : Inside Λ Ω) (i : Δ ≤ Λ) :
    Disk.Nets (cycles A ⊤ l q (i.trans h.le)) (cycles A ⊤ l q i) := by
  intro ε he
  let Z := {x : Hol A Ω ⊤ l (q+1) // limited A x ∧ δ x = 0}
  let R (x : Z) := val A (Cech.res (i.trans h.le) le_rfl x.val)
  choose W hw ho hx using fun x : Z => mem_nhds_iff.mp (near sm h x.property.1 he)
  have hk : IsCompact (val A '' {x : Hol A Ω ⊤ l (q+1) | limited A x ∧ δ x = 0}) :=
    compact_image sm _ (fun x h => closed_cycle x h) _ (fun _ h => h.continuous)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover W ho (by
    rintro _ ⟨x,hx',rfl⟩
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  refine ⟨R '' (s : Set Z),s.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  rintro _ ⟨x,⟨h₁,h₂⟩,rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs ⟨x,⟨h₁,h₂⟩,rfl⟩)
  let z := Cech.res h.le le_rfl (x - y.val)
  have hz : ∀ t p, ‖val A z t p‖ ≤ ε := by
    intro t p
    unfold z
    rw [val_res,val_sub,Pi.sub_apply,Pi.sub_apply,← dist_eq_norm_sub,dist_comm]
    exact (hw y hxy t (h₁.val_mem t) _ (subset_closure p.property)).le
  have hd : δ z = 0 := by
    unfold z
    rw [δ_res,δ_sub,h₂,y.property.2,sub_self,res_zero]
  refine ⟨R y,⟨y,hy,rfl⟩,_,⟨scale sm ε⁻¹ z,⟨scale_limit sm z he hz,by rw [δ_scale,hd,scale_zero]⟩,rfl⟩,?_⟩
  dsimp only [R,z]
  rw [res_scale,val_scale,smul_inv_smul₀ he.ne',res_res,res_sub,val_sub,add_sub_cancel]

theorem bounded_on (h : Inside Λ Ω) (x : Hol A Ω ⊤ l n) :
    ∃ N : ℕ, ∀ t p, ‖val A (Cech.res h.le le_rfl x) t p‖ ≤ (N:ℝ)+1 := by
  have hb (t : Pick l n) : ∃ N : ℕ, ∀ p ∈ core Λ Ω t, ‖val A x t p‖ ≤ (N:ℝ) := by
    obtain ⟨r,hr⟩ := (h.compact t).exists_bound_of_continuousOn (A.cont (x t)).continuousOn
    obtain ⟨N,hN⟩ := exists_nat_gt r
    exact ⟨N,fun p hp => (hr p hp).trans hN.le⟩
  choose N hn using hb
  let _ := Fintype.ofFinite (Pick l n)
  refine ⟨Finset.univ.sup N,fun t p => ?_⟩
  rw [val_res]
  apply (hn t _ (subset_closure p.property)).trans
  have he := Finset.le_sup (f := N) (Finset.mem_univ t)
  exact (Nat.cast_le.mpr he).trans (by linarith)

end Oka.Grauert.Compact
