module

public import Oka.HyperFiltrationExact

/-! Comparison between a page term and the associated graded under two exterior vanishings. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper.Filtration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (X : Abelian.SpectralObject D EInt) (n : ℤ)
variable {i j k : EInt}

def limitIso (r p q : ℤ) (hr : 2 ≤ r)
    (l : IsZero ((X.H (p+q+1)).obj (mk₁ (lo (q-r+2 : ℤ)))))
    (h : IsZero ((X.H (p+q-1)).obj (mk₁ (hi (q+r-1 : ℤ))))) :
    ((X.E₂SpectralSequence.page r hr).X (p,q)) ≅ grade X (p+q) (sliceArrow q) := by
  let a : EInt := (q-r+2 : ℤ)
  let b : EInt := (q+1 : ℤ)
  let c : EInt := (q+r-1 : ℤ)
  have u : a ≤ q := by simp [a]; omega
  have v : (q : EInt) ≤ b := by simp [b]
  have w : b ≤ c := by simp [b,c]; omega
  exact X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological
    r hr (p,q) a q b c rfl rfl rfl rfl (p+q-1) (p+q) (p+q+1) rfl ≪≫
    (X.isoMapFourδ₁Toδ₀' ⊥ a q b c bot_le u v w (p+q-1) (p+q) (p+q+1) l).symm ≪≫
    X.isoMapFourδ₄Toδ₃' ⊥ q b c ⊤ bot_le v w le_top (p+q-1) (p+q) (p+q+1) h
end Oka.Grauert.Hyper.Filtration
