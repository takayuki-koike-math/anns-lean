module

public import Oka.HyperCycles

/-! Exactness is preserved if the functor preserves the cycle short exact sequences. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated CochainComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable (K : CochainComplex C ℤ)

theorem factor_exact {A B : C} (T : ShortComplex C) (e : T.Exact)
    (a : A ⟶ T.X₁) [Epi a] (b : T.X₃ ⟶ B) [Mono b] :
    (ShortComplex.mk (a ≫ T.f) (T.g ≫ b) (by simp)).Exact := by
  let U := ShortComplex.mk T.f (T.g ≫ b) (by simp)
  let V := ShortComplex.mk (a ≫ T.f) (T.g ≫ b) (by simp)
  let u := ShortComplex.homMk (S₁ := T) (S₂ := U)
    (𝟙 _) (𝟙 _) b (by simp [U]) (by simp [U])
  let v := ShortComplex.homMk (S₁ := V) (S₂ := U)
    a (𝟙 _) (𝟙 _) (by simp [U,V]) (by simp [U,V])
  have : Epi u.τ₁ := inferInstanceAs (Epi (𝟙 T.X₁))
  have : IsIso u.τ₂ := inferInstanceAs (IsIso (𝟙 T.X₂))
  have : Mono u.τ₃ := inferInstanceAs (Mono b)
  have : Epi v.τ₁ := inferInstanceAs (Epi a)
  have : IsIso v.τ₂ := inferInstanceAs (IsIso (𝟙 T.X₂))
  have : Mono v.τ₃ := inferInstanceAs (Mono (𝟙 B))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono v).mpr
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono u).mp e)

theorem map_of_step (s : ∀ i, ((step K i).map F).ShortExact) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  intro j
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  apply (exactAt_iff' _ i (i+1) (i+1+1) (by simp) (by simp)).mpr
  have p : Epi (F.map (project K i)) := (s i).epi_g
  have m : Mono (F.map (enter K (i+1+1))) := (s (i+1+1)).mono_f
  have h := @factor_exact D _ _ _ _ _ (s (i+1)).exact
    (F.map (project K i)) p (F.map (enter K (i+1+1))) m
  change (ShortComplex.mk (F.map (project K i) ≫ F.map (enter K (i+1)))
    (F.map (project K (i+1)) ≫ F.map (enter K (i+1+1))) _).Exact at h
  simp only [← F.map_comp,project_enter] at h
  exact h
end Oka.Grauert.Hyper
