module

public import Oka.SectionRingRealization

/-! Finite tuples can always realize the values of a character on a Stein algebra. A compact level set of a single tuple then gives a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

theorem finite_values (H : IsStein X.A) (a : Obj X →ₐ[ℂ] ℂ) (s : I → Obj X) :
    ∃ x : X, ∀ i, eval x (s i) = a (s i) := by
  let t : I → Obj X := fun i => s i - X.scalars (a (s i))
  have l : Ideal.span (Set.range t) ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change a (s i - X.scalars (a (s i))) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (a.commutes _).symm
  by_contra! h
  have k : (1 : Obj X) ∈ Ideal.span (Set.range t) := by
    apply (GlobalZeros.global_fg X.T H X.coherent _ (Submodule.fg_span (Set.finite_range t)) _).mpr
    intro x
    obtain ⟨i,e⟩ := h x
    have u : IsUnit (global X.R x (t i)) := by
      apply (StalkRing.unit_iff X.T X.atlas _).mpr
      change eval x (s i - X.scalars (a (s i))) ≠ 0
      rw [map_sub,eval_scalar]
      exact sub_ne_zero.mpr e
    have q : t i ∈ Ideal.span (Set.range t) := Ideal.subset_span (Set.mem_range_self i)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ q) u]
    exact Submodule.mem_top
  exact one_ne_zero ((map_one a).symm.trans (l k))

theorem compact_level (H : IsStein X.A) (a : Obj X →ₐ[ℂ] ℂ) (s : I → Obj X)
    (k : IsCompact {x : X | ∀ i, eval x (s i) = a (s i)}) :
    ∃! x : X, eval x = a := by
  suffices ∃ x : X, eval x = a by
    obtain ⟨x,e⟩ := this
    exact ⟨x,e,fun _ t => eval_injective H (t.trans e.symm)⟩
  by_contra! h
  let U := fun r : Obj X => {x : X | eval x r ≠ a r}
  have o (r : Obj X) : IsOpen (U r) :=
    (isClosed_eq (eval_continuous r) continuous_const).isOpen_compl
  obtain ⟨F,c⟩ := k.elim_finite_subcover U o (fun x _ => Set.mem_iUnion.mpr (by
    by_contra! w
    exact h x (AlgHom.ext (fun r => not_not.mp (w r)))))
  obtain ⟨x,u⟩ := finite_values H a (Sum.elim s fun r : F => r.val)
  obtain ⟨r,m⟩ := Set.mem_iUnion.mp (c (show ∀ i, eval x (s i) = a (s i) from
    fun i => u (Sum.inl i)))
  obtain ⟨hr,v⟩ := Set.mem_iUnion.mp m
  exact v (u (Sum.inr ⟨r,hr⟩))
end Oka.Grauert.AnalyticSpace.SectionRing
