module

public import Oka.AnalyticPullbackClosed

/-! The defining ideal of the original fibre is exactly the contraction of the defining ideal of the new fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable (p : space u v a c) {D : Type} [CommRing D]

theorem maps_old : oldIdeal u v a c p ≤ (newIdeal u v a c b p).comap (fromFirst u v a c b p) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro s hs
  have t : f p.val.1 = r p.val.2 := square_points u v a c p
  obtain ⟨H,h⟩ := represents s
  obtain ⟨w,hw⟩ := of_hol (show Hol B (r p.val.2) H from t ▸ h.hol)
  change fromFirst u v a c b p (onStalk u p.val.1 s) ∈ newIdeal u v a c b p
  rw [compatible u v a c b p H s w h hw]
  apply Ideal.mem_map_of_mem
  have e : H (f p.val.1) = 0 := h.eval.symm.trans hs
  exact (hw.pull v).eval.trans ((congrArg H t).symm.trans e)

theorem detect_old (α : baseStalk A p.val.1 →+* D) (h : oldIdeal u v a c p ≤ RingHom.ker α) :
    ∃ θ : ringAt u v a c p →+* D, (∀ s, θ (fromFirst u v a c b p s) = α s) ∧
      newIdeal u v a c b p ≤ RingHom.ker θ := by
  let β := (α.comp (scalar a p.val.1)).comp (StalkRing.eval (unthick C) p.val.2)
  have k : ProductGerm.maximalAt C p.val.2 ≤ RingHom.ker β := by
    intro w hw
    change α (scalar a p.val.1 (eval (unthick C) p.val.2 w)) = 0
    rw [(mem_maximal (unthick C) _).mp hw,map_zero,map_zero]
  have e : Compatible u v a c p α β := by
    intro H s t hs ht
    have l : s - scalar b (f p.val.1) (H (f p.val.1)) ∈
        ProductGerm.maximalAt B (f p.val.1) :=
      (hs.sub (rep_const b _)).eval.trans (sub_self _)
    have q := RingHom.mem_ker.mp (h (Ideal.mem_map_of_mem _ l))
    rw [map_sub,onStalk_scalar u a b,map_sub,sub_eq_zero] at q
    have w : f p.val.1 = r p.val.2 := square_points u v a c p
    have ht' : eval (unthick C) p.val.2 (onStalk v p.val.2 t) = H (r p.val.2) :=
      (ht.pull v).eval
    exact q.trans (congrArg (α.comp (scalar a p.val.1))
      ((congrArg H w).trans ht'.symm))
  obtain ⟨θ,⟨l,t⟩,_⟩ := extend u v a c b p α β e (n := 1) (by rw [pow_one]; exact k)
  refine ⟨θ,l,Ideal.map_le_iff_le_comap.mpr ?_⟩
  intro w hw
  change θ (fromSecond u v a c b p w) = 0
  exact (t w).trans (k hw)

theorem closed_comap :
    (newIdeal u v a c b p).comap (fromFirst u v a c b p) = oldIdeal u v a c p := by
  refine le_antisymm ?_ (maps_old u v a c b p)
  let q := Ideal.Quotient.mk (oldIdeal u v a c p)
  obtain ⟨θ,l,k⟩ := detect_old u v a c b p q (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact fun s hs => Ideal.Quotient.eq_zero_iff_mem.mp ((l s).symm.trans (k hs))
end Oka.Grauert.AnalyticPullback
