module

public import Oka.HyperPageMaps
public import Oka.HyperCycleMap

/-! Splice a short exact sequence with the kernel and cokernel of a specified differential to obtain five exact terms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {U A V W B : D}

structure FiveTerms (U A V W B : D) (d : V ⟶ W) where
  first : U ⟶ A
  second : A ⟶ V
  fourth : W ⟶ B
  mono : Mono first
  exact : (mk₄ first second d fourth).Exact

theorem exact_four (f : U ⟶ A) (g : A ⟶ V) (d : V ⟶ W) (i : W ⟶ B)
    (l : (mk₂ f g).Exact) (m : (mk₂ g d).Exact) (r : (mk₂ d i).Exact) :
    (mk₄ f g d i).Exact :=
  ComposableArrows.exact_of_δ₀ l
    (ComposableArrows.exact_of_δ₀ (S := mk₃ g d i) m r)

theorem transport_pair (S : ShortComplex D) (h : S.Exact)
    (a : U ⟶ S.X₁) [Epi a] (e : A ≅ S.X₂) (b : S.X₃ ⟶ V) [Mono b] :
    (mk₂ (a ≫ S.f ≫ e.inv) (e.hom ≫ S.g ≫ b)).Exact := by
  let T := ShortComplex.mk (a ≫ S.f) (S.g ≫ b) (by simp)
  let T' := ShortComplex.mk (a ≫ S.f ≫ e.inv) (e.hom ≫ S.g ≫ b) (by simp)
  let i : T' ≅ T := ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
    (by simp [T,T']) (by simp [T,T'])
  exact ((ShortComplex.exact_iff_of_iso i).mpr (factor_exact S h a b)).exact_toComposableArrows

def FiveTerms.splice (d : V ⟶ W) (S : ShortComplex D) (e : S.ShortExact)
    (l : U ≅ S.X₁) (m : A ≅ S.X₂) (r : S.X₃ ≅ kernel d)
    (j : cokernel d ⟶ B) [Mono j] : FiveTerms U A V W B d where
  first := l.hom ≫ S.f ≫ m.inv
  second := m.hom ≫ S.g ≫ r.hom ≫ kernel.ι d
  fourth := cokernel.π d ≫ j
  mono := by let _ := e.mono_f; infer_instance
  exact := by
    let _ := e.epi_g
    apply exact_four
    · exact transport_pair S e.exact l.hom m (r.hom ≫ kernel.ι d)
    · simpa only [comp_id,assoc] using! (factor_exact _ (ShortComplex.exact_kernel d)
        (m.hom ≫ S.g ≫ r.hom) (𝟙 W)).exact_toComposableArrows
    · simpa only [id_comp] using! (factor_exact _ (ShortComplex.exact_cokernel d)
        (𝟙 V) j).exact_toComposableArrows
end Oka.Grauert.Hyper
