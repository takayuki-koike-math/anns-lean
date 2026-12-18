module

public import Oka.ForsterRows
public import Oka.ThickeningA

/-! On a Stein space, a finite family suffices as soon as its germs span all global germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

theorem global_span (H : IsStein X.A) (m : Coherent X.R M) (x : X)
    {J : Type} (s : J → Sec M ⊤)
    (h : let _ := StalkModule.structureAt X.scalars M x
         ∀ u : Sec M ⊤, atGerm u x ∈
           Submodule.span (X.LocalRing x) (Set.range fun j => atGerm (s j) x)) :
    generates X.scalars M x (fun j => atGerm (s j) x) := by
  let _ := StalkModule.structureAt X.scalars M x
  obtain ⟨I,t,g,U,k,l⟩ := X.T.compact_theoremA H m (isCompact_singleton (x := x))
  have hu : x ∈ U := k rfl
  have he := germs_generate X.scalars l hu
  unfold generates at he ⊢
  dsimp only at he ⊢
  apply top_unique
  rw [← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change ComplexStalk.germ X.scalars M hu (rst M le_top (g i)) ∈ _
  rw [ComplexStalk.at_res]
  exact h (g i)

theorem full_range {I J R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (u : J → I → R) (h : Submodule.span R (Set.range u) = ⊤)
    (f : (I → R) →ₗ[R] N) (v : I → R) :
    f v ∈ Submodule.span R (Set.range fun j => f (u j)) := by
  rw [show Set.range (fun j => f (u j)) = f '' Set.range u from
    Set.range_comp f u,← Submodule.map_span,h]
  exact ⟨v,Submodule.mem_top,rfl⟩
end Oka.Grauert.Forster
