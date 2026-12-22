module

public import ANNS.ChapterIII.UedaTangentOrder

/-! # ANNS V.4.6. Tangential harmonicity of finite sums with normal monomials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {m k : ℕ} {p y : ℂ × ℂ} {f g : ℂ × ℂ → ℂ} {χ : ℂ × ℂ → ℝ} {t ε : ℝ}

namespace Plane

/-- Vanishing of the tangential Levi form throughout a neighborhood. -/
structure Flat (p : ℂ × ℂ) (g : ℂ × ℂ → ℂ) : Prop where
  smooth : ContDiffAt ℝ 2 g p
  vanish : ∀ᶠ y in 𝓝 p, levi g y T T = 0

namespace Flat

theorem order (h : Flat p g) (k : ℕ) : TangentOrder p k g :=
  .zero k h.vanish

theorem congr (h : Flat p f) (e : f =ᶠ[𝓝 p] g) : Flat p g := by
  refine ⟨h.smooth.congr_of_eventuallyEq e.symm,?_⟩
  filter_upwards [h.vanish,e.eventuallyEq_nhds] with y hy he
  rw [← levi_congr he,hy]

theorem add (h : Flat p f) (h' : Flat p g) : Flat p (fun z => f z + g z) := by
  refine ⟨h.smooth.add h'.smooth,?_⟩
  filter_upwards [h.vanish,h'.vanish,c2_near h.smooth,c2_near h'.smooth]
    with y hy hy' df dg
  rw [levi_add df dg,hy,hy',zero_add]

theorem conjugate (h : Flat p f) : Flat p (fun z => conj (f z)) := by
  refine ⟨smooth_co h.smooth,?_⟩
  filter_upwards [h.vanish,c2_near h.smooth] with y hy df
  rw [levi_conj df,hy,map_zero]

theorem step (h : Flat p f) : Flat p (fun z => z.2 * f z) := by
  refine ⟨contDiffAt_snd.mul h.smooth,?_⟩
  filter_upwards [h.vanish,c2_near h.smooth] with y hy df
  rw [horizontal df,hy,mul_zero]

theorem mono (h : Flat p f) (k : ℕ) : Flat p (fun z => f z * z.2^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih.step.congr
    exact Eventually.of_forall fun y => by dsimp; rw [pow_succ]; ring

theorem term (h : Flat p f) (m k : ℕ) :
    Flat p (fun z => f z * z.2^m * (conj z.2)^k) := by
  apply (((h.mono m).conjugate.mono k).conjugate).congr
  exact Eventually.of_forall fun y => by
    simp only [map_mul,map_pow,starRingEnd_self_apply]

theorem sum {ι : Type} (s : Finset ι) (a : ι → ℂ × ℂ → ℂ) (h : ∀ i ∈ s, Flat p (a i)) :
    Flat p (fun y => ∑ i ∈ s, a i y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const,Eventually.of_forall fun y => levi_const _ _ _ _⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Flat

theorem correction (h : Flat p f) (e : TangentOrder p k g) (dg : ContDiffAt ℝ 2 g p) :
    TangentOrder p k (fun z => -f z + g z) :=
  ((h.order k).neg h.smooth).add e h.smooth.neg dg

end Plane

end ANNS.ChapterIII.UedaLevi
