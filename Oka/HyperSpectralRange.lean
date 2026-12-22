module

public import Oka.HyperSpectralPropagation
public import Oka.DerivedAdditive

/-! Support bounds and propagation of exactness properties for a right derived spectral sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (M : DerivedCategory.Plus C)
variable {P : D → Prop}

theorem Stable.second (s : Stable P) (t : ∀ (p : ℕ) (q : ℤ), P ((F.rightDerived p).obj (coh M q))) (x : ℤ × ℤ) :
    P (((sequence F M).page 2).X x) := by
  obtain ⟨p,q⟩ := x
  rcases lt_or_ge p 0 with h | h
  · exact s.zero (negative_column F M p q h)
  · obtain ⟨p,rfl⟩ : ∃ i : ℕ, p = (i : ℤ) := ⟨p.toNat,by omega⟩
    exact s.of_iso (pageTwo F M p q) (t p q)

theorem spectral_zero (r p q : ℤ) (hr : 2 ≤ r)
    (h : p < 0 ∨ IsZero (coh M q) ∨ IsZero ((F.rightDerived p.toNat).obj (coh M q))) :
    IsZero (((sequence F M).page r hr).X (p,q)) := by
  apply pages_zero
  rcases lt_or_ge p 0 with l | l
  · exact negative_column F M p q l
  obtain ⟨p,rfl⟩ : ∃ i : ℕ, p = (i : ℤ) := ⟨p.toNat,by omega⟩
  refine IsZero.of_iso ?_ (pageTwo F M p q)
  rcases h with e | e | e
  · omega
  · let _ := Horseshoe.derived_additive F p
    exact (F.rightDerived p).map_isZero e
  · simpa only [Int.toNat_natCast] using e

theorem spectral_bounds (a : ℤ) [M.IsGE a] (r p q : ℤ) (hr : 2 ≤ r)
    (h : p < 0 ∨ q < a) :
    IsZero (((sequence F M).page r hr).X (p,q)) :=
  spectral_zero F M r p q hr (h.imp id (fun e => Or.inl (M.isZero_homology_of_isGE a q e)))

theorem grade_zero (a : ℤ) [M.IsGE a] (n q : ℤ)
    (h : n < q ∨ IsZero (coh M q) ∨ IsZero ((F.rightDerived (n-q).toNat).obj (coh M q))) :
    IsZero ((convergence F M a n).gr q) := by
  let r := max 2 (max (q-a+2) (n-q+1))
  exact (spectral_zero F M r (n-q) q (by omega)
    (h.imp_left (fun _ => by omega))).of_iso
      ((convergence F M a n).stable r q (by omega) (by omega) (by omega)).symm
end Oka.Grauert.Hyper
