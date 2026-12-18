module

public import Oka.IdealMapsTower
public import Oka.SaturationStein

/-! The adjunction between global ideals and systems of local ideals. Taking global sections after extending an ideal computes saturation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

def sections (P : Ideals S) : Ideal (Coeff S ⊤) :=
  ⨅ p, Ideal.comap (StalkRing.global S p) (P p)

theorem mem_sections (s : Coeff S ⊤) : s ∈ sections P ↔ ∀ p, StalkRing.global S p s ∈ P p := by
  simp only [sections,Submodule.mem_iInf,Ideal.mem_comap]

theorem adjoint (K : Ideal (Coeff S ⊤)) : AnalyticSets.ext K ≤ P ↔ K ≤ sections P := by
  constructor
  · intro h t ht
    exact (mem_sections t).mpr fun p => h p (Ideal.mem_map_of_mem _ ht)
  intro h p
  exact Ideal.map_le_iff_le_comap.mpr fun t ht => (mem_sections t).mp (h ht) p

theorem sections_mono (h : P ≤ Q) : sections P ≤ sections Q :=
  fun s hs => (mem_sections s).mpr fun p => h p ((mem_sections s).mp hs p)

theorem Global.recover (h : Global P) : AnalyticSets.ext (sections P) = P := by
  refine le_antisymm ((adjoint _).mpr le_rfl) ?_
  obtain ⟨K,rfl⟩ := h
  exact fun _ => Ideal.map_mono ((adjoint _).mp le_rfl)

include D c in
theorem sections_ext (b : Atlas B) (hr : Coherent S (SheafOfModules.unit S))
    (K : Ideal (Coeff S ⊤)) : sections (AnalyticSets.ext K) = AnalyticSets.sat K := by
  ext s
  exact (mem_sections s).trans (AnalyticSets.mem_sat D b c K s hr).symm

theorem sections_along (E : Set Y) : sections (Components.along D E) = zeroIdeal D E := by
  ext s
  rw [mem_sections]
  constructor
  · intro h y hy
    obtain ⟨U,hp,t,k,e⟩ := h y
    have w := congrArg (StalkRing.eval D y) e
    rw [eval_germ,eval_global,k _ hy] at w
    exact w.symm
  intro h p
  exact ⟨⊤,trivial,s,fun x hx => h x.val hx,rfl⟩
end Oka.Grauert.IdealFamily
