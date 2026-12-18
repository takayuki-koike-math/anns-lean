module

public import Oka.HyperFiltration

/-! A short exact sequence for every pair of filtration indices. Its quotient is the term with infinite exterior endpoints. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper.Filtration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (X : Abelian.SpectralObject D EInt) (n : ℤ)
variable {i j k : EInt}

abbrev grade (u : i ⟶ j) := X.E (lo i) u (hi j) (n-1) n (n+1)

abbrev proj (u : i ⟶ j) : stage X n j ⟶ grade X n u :=
  X.opcyclesToE (lo i) u (hi j) (lo j) (Subsingleton.elim ..) (n-1) n (n+1)

abbrev raw (u : i ⟶ j) : ShortComplex D :=
  X.cokernelSequenceOpcyclesE (lo i) u (hi j) (lo j) (Subsingleton.elim ..) (n-1) n (n+1)

theorem rise_proj (u : i ⟶ j) : rise X n u ≫ proj X n u = 0 := by
  rw [← cancel_epi (onto X n i),← assoc,onto_rise,comp_zero]
  exact (raw X n u).zero

abbrev row (u : i ⟶ j) : ShortComplex D :=
  ShortComplex.mk _ _ (rise_proj X n u)

theorem exact (u : i ⟶ j) : (row X n u).ShortExact := by
  let l := ShortComplex.homMk (S₁ := raw X n u) (S₂ := row X n u)
    (onto X n i) (𝟙 _) (𝟙 _) (by rw [comp_id]; exact onto_rise X n u)
    (by rw [id_comp,comp_id]; rfl)
  have a : Epi l.τ₁ := inferInstanceAs (Epi (onto X n i))
  have b : IsIso l.τ₂ := inferInstanceAs (IsIso (𝟙 (stage X n j)))
  have c : Mono l.τ₃ := inferInstanceAs (Mono (𝟙 (grade X n u)))
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono l).mp
      (X.cokernelSequenceOpcyclesE_exact ..))
    (rise_mono X n u) (inferInstanceAs (Epi (proj X n u)))

theorem zero_stage (h : IsZero ((X.H n).obj (mk₁ (lo i)))) :
    IsZero (stage X n i) := h.of_epi (onto X n i)

theorem full_stage (h : IsZero ((X.H n).obj (mk₁ (hi i)))) :
    IsIso (inc X n i) := X.isIso_fromOpcycles _ _ _ _ _ h
end Oka.Grauert.Hyper.Filtration
