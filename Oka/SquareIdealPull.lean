module

public import Oka.IdealOverQuotient
public import Oka.IdealFamilyPull

/-! Compatibility of the scalar maps gives an inclusion of the two pulled ideal families. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {A : Functions X} {A' : Functions X'} {B : Functions Y} {B' : Functions Y'}
variable {T : Thickening R A} {D : Thickening S B} {T' : Thickening R' A'} {D' : Thickening S' B'}
variable {F : Grauert.Map A B f} {F' : Grauert.Map A' B' g}
variable (u : Layers.Lift T D F) (u' : Layers.Lift T' D' F')
variable {η : Ringed.Arrow R' R h}
variable {κ : Ringed.Arrow S' S k} (sq : BaseSquare.Commutes u.σ u'.σ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {P P₁ : Ideals S} {Q Q₁ : Ideals S'}

include sq in
theorem scalar_square (z : X') (a : Coeff S U) (hz : f (h z) ∈ U) (hz' : k (g z) ∈ U) :
    Ringed.scalar η z (RegularSequence.pullAt u (h z) (StalkRing.germ S hz a)) =
      RegularSequence.pullAt u' z (Ringed.scalar κ (g z) (StalkRing.germ S hz' a)) := by
  rw [RegularSequence.pullAt_germ,Ringed.scalar_germ,Ringed.scalar_germ,
    RegularSequence.pullAt_germ]
  exact (StalkRing.restrict R' (inc sq U) (show z ∈ pre g (pre k U) from hz')
    (pull η (pre f U) (pull u.σ U a))).symm.trans
      (congrArg (StalkRing.germ R' (show z ∈ pre g (pre k U) from hz')) (sq.scalars U a))

include sq in
theorem maps_pulled (l : IdealOver.Maps κ P Q) :
    IdealOver.Maps η (IdealFamily.pulled u P) (IdealFamily.pulled u' Q) := by
  intro z
  have r : P (f (h z)) ≤ Ideal.comap (RegularSequence.pullAt u (h z))
      (Ideal.comap (Ringed.scalar η z) (IdealFamily.pulled u' Q z)) := by
    intro s hs
    obtain ⟨U,_,hz,a,rfl⟩ := StalkRing.repr s (show f (h z) ∈ (⊤ : Opens Y) from trivial)
    have hz' : k (g z) ∈ U := sq.square z ▸ hz
    have t : StalkRing.germ S hz' a ∈ P (k (g z)) := by
      suffices ∀ (y : Y) (hy : y ∈ U), f (h z) = y → StalkRing.germ S hy a ∈ P y from
        this _ hz' (sq.square z)
      intro y _ e
      subst y
      exact hs
    rw [Ideal.mem_comap,Ideal.mem_comap,scalar_square u u' sq z a hz hz']
    exact Ideal.mem_map_of_mem _ (l _ _ t)
  exact fun _ hx => Ideal.map_le_iff_le_comap.mpr r hx
end Oka.Grauert.BaseSquare
