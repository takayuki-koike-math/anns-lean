module

public import Oka.LocalLifts

/-! Dimension shift for sheaf cohomology and extension of germs in the first quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {X : Type} [TopologicalSpace X]
variable {F G H : AbSheaf X} {U W T Y : Opens X}


abbrev step (F : AbSheaf X) : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

theorem step_exact (F : AbSheaf X) : (step F).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (Injective.ι F))
    (inferInstanceAs (Mono (Injective.ι F))) (inferInstanceAs (Epi (cokernel.π (Injective.ι F))))

theorem step_delta (F : AbSheaf X) (n : ℕ) :
    Function.Surjective (Sheaf.H.δ (step_exact F) n (n+1) rfl) := by
  intro x
  exact Sheaf.H.longSequence_exact₁ (step_exact F) x
    (Subsingleton.elim (α := (Injective.under F).H (n+1)) _ _) rfl

theorem vanish_one (F : AbSheaf X) (h : Function.Surjective (aa (step F).g ⊤)) :
    Subsingleton (F.H 1) := by
  let S := step F
  let e := Sheaf.H.equiv₀ S.X₂ (isTerminalTop (α := Opens X))
  let d := Sheaf.H.equiv₀ S.X₃ (isTerminalTop (α := Opens X))
  have hz (x : F.H 1) : x = 0 := by
    obtain ⟨y,rfl⟩ := step_delta F 0 x
    obtain ⟨t,ht⟩ := h (d y)
    have he : Sheaf.H.map S.g 0 (e.symm t) = y := by
      apply d.injective
      rw [show d _ = aa S.g ⊤ (e (e.symm t)) from
        (Sheaf.H.equiv₀_naturality isTerminalTop S.g (e.symm t)).symm,e.apply_symm_apply]
      exact ht
    rw [← he]
    exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
      ((Sheaf.H.longSequence_exact (step_exact F) 0 1 rfl).zero 1)) (e.symm t)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem shift_vanish (F : AbSheaf X) (n : ℕ) (h : Subsingleton ((step F).X₃.H n)) :
    Subsingleton (F.H (n+1)) := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := step_delta F n x
  obtain ⟨b,rfl⟩ := step_delta F n y
  rw [h.elim a b]

theorem lift_of_vanish {S : ShortComplex (AbSheaf X)} (hS : S.ShortExact)
    (h : Subsingleton (S.X₁.H 1)) : Function.Surjective (aa S.g ⊤) :=
  fun s => Sheaf.H.longSequence_equiv₀_exact₃ hS (isTerminalTop (α := Opens X)) s (h.elim _ _)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {E : AbSheaf D}

def Extends (R : Axes V) (F : AbSheaf D) : Prop :=
  ∀ {K : Set V}, Brick R K → ∀ {U : Opens D}, K ⊆ region U →
    ∀ s : ASec F U, ∃ t : ASec F ⊤, ∃ W : Opens D, K ⊆ region W ∧
      ∃ i : W ≤ U, rr F i s = rr F le_top t

theorem step_extends (h : Splittable R E) : Extends R (step E).X₃ := by
  intro K hK U hu s
  obtain ⟨W,hw,i,t,ht⟩ := lift_near (step_exact E) h s hK hu
  obtain ⟨b,hb⟩ := injective_surj (Injective.under E) (le_top (a := W)) t
  refine ⟨aa (step E).g ⊤ b,W,hw,i,?_⟩
  rw [rr_aa,← ht]
  exact congrArg (aa (step E).g W) hb.symm

omit [FiniteDimensional ℂ V] in
theorem Extends.split (h : Extends R E) : Splittable R E := by
  intro A B ha hb _ _ U W hu hw s
  obtain ⟨b,Y,hy,i,he⟩ := h (ha.inter hb)
    (by rw [region_inf]; exact inter_subset_inter hu hw) s
  obtain ⟨P,Q,hp,hq,j,k,l⟩ := shrink_overlap ha.compact hb.compact hu hw hy
  refine ⟨P,Q,hp,hq,j,k,rr E le_top b,0,?_⟩
  rw [map_zero,sub_zero,rr_rr]
  have hh := congrArg (rr E l) he
  rwa [rr_rr,rr_rr] at hh
end

end Oka.Cartan
