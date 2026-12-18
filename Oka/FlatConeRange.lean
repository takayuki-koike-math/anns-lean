module

public import Oka.FlatConeArrow
public import Oka.FlatConeCorrection

/-! Descending induction on a finite tail of the comparison cone. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}

theorem flat_subsingleton {M : Type} [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.Flat R M :=
  Module.Flat.of_retract (0 : M →ₗ[R] R) 0
    (LinearMap.ext fun _ => Subsingleton.elim _ _)

def TermFlat (C : Cochains R) : Prop := ∀ j, Module.Flat R (C.X j)

theorem Ready.flat_cone (r : Ready ⊥ C j F) (h : TermFlat C) :
    Module.Flat R F.cone.range := by
  induction r with
  | top j t =>
    have := t j le_rfl
    exact flat_subsingleton
  | @cons j I J K F G s r ih =>
    have := G.finite
    have := h j
    have : Module.Flat R (C.X j × (J → R)) := flat_product
    exact flat_range s.exact

theorem Ready.correct (r : Ready ⊥ C j F) (h : TermFlat C)
    {v : C.X (j-1) × (I → R)}
    (t : F.cone v ∈ P • (⊤ : Submodule R (C.X j × (J → R)))) :
    ∃ w ∈ P • (⊤ : Submodule R (C.X (j-1) × (I → R))), F.cone w = F.cone v := by
  obtain ⟨_,_,s,u⟩ := r.next
  have := u.flat_cone h
  exact correct_multiple s.exact t
end Oka.Grauert.Perfect
