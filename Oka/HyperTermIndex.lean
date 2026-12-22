module

public import Oka.HyperIntervalTower

/-! Indexing a first-page spectral sequence for the cochain filtration, allowing an arbitrary translation of the columns. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
open Abelian.SpectralObject
variable (l : ℤ)

def core : SpectralSequenceDataCore EInt (fun r ↦ ComplexShape.up' (⟨r, 1-r⟩ : ℤ × ℤ)) 1 where
  deg pq := pq.1 + pq.2 + l
  i₀ r pq _ := (-pq.1 - l - r + 1 :)
  i₁ pq := (-pq.1 - l :)
  i₂ pq := (-pq.1 - l + 1 :)
  i₃ r pq _ := (-pq.1 - l + r :)
  le₀₁ := by intros; simp; omega
  le₁₂ := by intros; simp
  le₂₃ := by intros; simp; omega
  hc := by rintro r pq _ rfl _; dsimp; omega
  hc₀₂ := by rintro r pq _ rfl _; dsimp; lia +mbtc
  hc₁₃ := by rintro r pq _ rfl _; dsimp; lia +mbtc
  antitone_i₀ := by intros; simp; omega
  monotone_i₃ := by intros; simp; omega
  i₀_prev := by rintro r r' pq _ rfl _ _; dsimp; lia +mbtc
  i₃_next := by rintro r r' pq _ rfl _ _; dsimp; lia +mbtc

instance : (core l).HasFirstPageComputation where
  hi₀₁ pq := by dsimp [core]; lia +mbtc
  hi₂₃ pq := by dsimp [core]

instance (E : Abelian.SpectralObject C EInt) : E.HasSpectralSequence (core l) where
  isZero_H_obj_mk₁_i₀_le _ _ _ hpq _ _ _ _ := (hpq _ rfl).elim
  isZero_H_obj_mk₁_i₃_le r _ pq hpq _ _ _ _ :=
    (hpq (pq - (r, 1-r)) (by simp)).elim
end Oka.Grauert.Hyper.Terms
