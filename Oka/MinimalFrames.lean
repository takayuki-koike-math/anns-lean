module

public import Oka.StalkFlat
public import Oka.AnalyticRankLocus

/-! The size of a residue fibre is the minimum number of local generators, and the rank of every local frame. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


include hc

theorem basis_size (v : I → G c M p) (hv : Function.Bijective (synthesized c M p v)) :
    size D c M p = Fintype.card I := by
  have hg := (onto_iff c M p v).mp hv.surjective
  have he : Function.Bijective (columns D c M p v) := by
    refine ⟨?_,columns_surjective D c M p b hc v hg⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z,hz,he⟩ := lift_relation D c M p b hc v hg a ha
    have e : z = 0 := hv.injective (hz.trans (map_zero _).symm)
    exact funext fun i => (he i).symm.trans (by simp only [e,Pi.zero_apply,map_zero])
  exact (LinearEquiv.ofBijective _ he).finrank_eq.symm.trans (Module.finrank_pi ℂ)

theorem size_of_near {r : ℕ} (h : FreeNear M p r) : size D c M p = r := by
  obtain ⟨U,hp,I,fI,e,⟨t⟩⟩ := h
  exact (basis_size D c M p b hc _ (frame_basis c M p (frame_of_iso t) hp)).trans e

theorem constant_of_near {r : ℕ} (h : FreeNear M p r) :
    ∀ᶠ y in 𝓝 p, size D c M y = r :=
  (FreeNear.eventually M p h).mono fun y hy => size_of_near D c M y b hc hy

theorem minimal (hM : M.IsFiniteType) :
    ∃ (U : Opens Y), p ∈ U ∧ ∃ s : Fin (size D c M p) → Sec M U, Generates M s := by
  have := finite D c M p b hc hM
  let v := Module.finBasis ℂ (space D c M p)
  choose w hw using fun i => Submodule.Quotient.mk_surjective _ (v i)
  have h : Function.Surjective (columns D c M p w) := by
    have e : project D c M p ∘ w = v := funext hw
    rw [columns,e,← LinearMap.range_eq_top,Fintype.range_linearCombination,v.span_eq]
  obtain ⟨U,hp,s,hs,_⟩ := sections c M p w hM (generate_of_columns D c M p b w hM h)
  exact ⟨U,hp,s,hs⟩

theorem lower {s : I → Sec M U} (hs : Generates M s) (hp : p ∈ U) :
    size D c M p ≤ Fintype.card I :=
  size_le D c M p b hc _ (germs_generate c hs hp)

theorem columns_injective (v : I → G c M p) (hv : generates c M p v)
    (e : size D c M p = Fintype.card I) : Function.Injective (columns D c M p v) := by
  have hs := columns_surjective D c M p b hc v hv
  have := Module.Finite.of_surjective _ hs
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Module.finrank_pi ℂ).trans e.symm)).mpr hs

end Oka.Grauert.LocalRank
