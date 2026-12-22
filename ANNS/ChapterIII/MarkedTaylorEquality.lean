module

public import ANNS.ChapterIII.MarkedTaylorImage

/-! # ANNS III.2.71–72. A one-sided inclusion of transported ideals forces equality by Noetherianity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor

open Set IsLocalRing
open scoped Classical
open SurfaceDescent SurfaceDescent.Curve

variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {P : Ideal A}
    {I J : Ideal B} {ι : Type} [Fintype ι]
    {n m k : ℕ} {x y : A}

variable (w : Frame α P ι) (f g : A →+* B)

theorem equal_of_inclusion [IsNoetherianRing A] (hf : Function.Surjective f)
    (hg : Function.Bijective g) (D : Ideal A) (e : Ideal.map f D ≤ Ideal.map g D) :
    Ideal.map f D = Ideal.map g D := by
  have wf : WellFounded ((· > ·) : Ideal A → Ideal A → Prop) :=
    _root_.IsNoetherian.wf (R := A) (M := A) inferInstance
  induction D using wf.induction with
  | h D ih =>
    let H := Ideal.comap f (Ideal.map g D)
    have v : D ≤ H := Ideal.map_le_iff_le_comap.mp e
    have u : Ideal.map f H = Ideal.map g D :=
      Ideal.map_comap_of_surjective f hf _
    by_cases t : D = H
    · exact (congrArg (Ideal.map f) t).trans u
    have a := ih H (lt_of_le_of_ne v t) (u.le.trans (Ideal.map_mono v))
    have b := congrArg (Ideal.comap g) (u.symm.trans a)
    rw [Ideal.comap_map_of_bijective g hg,Ideal.comap_map_of_bijective g hg] at b
    exact (t b).elim

theorem map_eq [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (w : Frame α (maximalIdeal A) ι)
    (hf : Function.Surjective f) (hg : Function.Bijective g)
    (c : Coeff α) (e : ∀ b, f (α b) = g (α b))
    (v : ∀ i, offset w f g i ∈ J) (D : Ideal A) (n : ℕ)
    (h : J ^ n ≤ Ideal.map g D)
    (a : ∀ j < n, Ideal.map g (jet α D j) * J ^ j ≤ Ideal.map g D) :
    Ideal.map f D = Ideal.map g D := by
  apply equal_of_inclusion f g hf hg
  apply map_le f g w c e _ v n h a
  intro i
  rw [← map_maximalIdeal_of_surjective g hg.surjective]
  exact Ideal.mem_map_of_mem _ (w.inside i)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
