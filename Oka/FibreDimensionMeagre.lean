module

public import Oka.FibreDimensionBaire

/-! Local fibre dimension bounds without properness. A jump with insufficient source dimension has meagre coordinate image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
open scoped ENat
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem jump_no_interior (f : X ⟶ Y) (a : AnalyticSubset X.A E) (b : Below E (m+q))
    (s : Fin m → Y.A.Global) :
    interior (Y.A.tuple s '' jumpOn f E q) = ∅ := by
  induction m generalizing E with
  | zero =>
    rw [zero_add] at b
    apply eq_empty_of_forall_notMem
    intro v h
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := interior_subset h
    exact (b x hx.1).not_ge (hx.2.trans (localDim_mono X.A
      (Eventually.of_forall fun _ z => z.1)))
  | succ m ih =>
    by_contra h
    let g : X → ℂ := fun z => Y.A.val (s 0) (f.base z)
    obtain ⟨t,u,V,o,⟨v,hv⟩,H⟩ := open_slice (constantValues_countable a g)
      isOpen_interior (ne_empty_iff_nonempty.mp h)
    let D : Set Y := {y | Y.A.val (s 0) y = t}
    have d : AnalyticSubset X.A (f.base ⁻¹' D) :=
      analytic_preimage f.hol (level Y.atlas (s 0) t)
    have r : Below E (m+q+1) := by rwa [show m+q+1 = m+1+q by omega]
    have e := ih (AnalyticSets.inter a d) (r.cut a d u) (fun j => s j.succ)
    rw [jump_inter] at e
    have l : V ⊆ Y.A.tuple (fun j : Fin m => s j.succ) '' (jumpOn f E q ∩ D) := by
      intro z hz
      obtain ⟨w,hw,l,k⟩ := H z hz
      obtain ⟨y,hy,rfl⟩ := interior_subset hw
      exact ⟨y,⟨hy,l⟩,funext k⟩
    exact (show v ∉ (∅ : Set (Fin m → ℂ)) from notMem_empty _) (e ▸ interior_maximal l o hv)

theorem jump_meagre (f : X ⟶ Y) (a : AnalyticSubset X.A E) (b : Below E (m+q))
    (s : Fin m → Y.A.Global) :
    IsMeagre (Y.A.tuple s '' jumpOn f E q) := by
  have h : IsSigmaCompact (onSet f E q) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr (onSet_analytic f a q).closed.sigmaCompactSpace
  exact meagre_of_sigmaCompact ((h.image f.base.hom.continuous).image (Y.A.tuple_cont s))
    (jump_no_interior f a b s)

theorem image_meagre (f : X ⟶ Y) (a : AnalyticSubset X.A E) (b : Below E m)
    (s : Fin m → Y.A.Global) :
    IsMeagre (Y.A.tuple s '' (f.base '' E)) := by
  rw [← jumpOn_zero]
  exact jump_meagre (m := m) (q := 0) f a b s
end Oka.Grauert.AnalyticSpace.FibreDimension
