module

public import Oka.ManifoldAtlas
public import Oka.GrauertDegreeZero

/-! Pullback of functions and the derived direct image for an ordinary
holomorphic map between finite dimensional complex manifolds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Metric
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {U V W : Opens X} {j : X → Y} {d : ℕ}
variable {f : TopCat.of X ⟶ TopCat.of Y}


def Map.ofPull (h : ∀ (D : Opens Y) (s : Coeff B.R D),
    ∃ t : Coeff A.R (pre f D), ∀ x : pre f D, A.ev x t = B.ev ⟨f x,x.property⟩ s) :
    Map A B f := by
  choose p hp using h
  let r (D : Opens Y) : Coeff B.R D →+* Coeff A.R (pre f D) :=
    { toFun := p D
      map_one' := A.ext fun x => by rw [hp,map_one,map_one]
      map_zero' := A.ext fun x => by rw [hp,map_zero,map_zero]
      map_add' := fun _ _ => A.ext fun x => by rw [hp,map_add,map_add,hp,hp]
      map_mul' := fun _ _ => A.ext fun x => by rw [hp,map_mul,map_mul,hp,hp] }
  refine ⟨{hom := {app := fun D => RingCat.ofHom (r D.unop), naturality := ?_}},fun s x => hp _ s x⟩
  intro D P i
  ext s
  change p P.unop (ρ B.R i.unop.le s) = ρ A.R (pre_le f i.unop.le) (p D.unop s)
  apply A.ext
  intro x
  rw [hp,A.res,hp,B.res]

section
variable {n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable {D : Opens X} {T : Opens Y}
variable {u : D → T} (hu : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ u)

def manifoldMap : Map (manifold (Fin d → ℂ) D) (manifold (Fin n → ℂ) T)
    (TopCat.ofHom ⟨u,hu.continuous⟩) := by
  apply Map.ofPull
  intro L s
  let g := functionOfSection T L (E := Fin n → ℂ) s
  let P := pre (TopCat.ofHom ⟨u,hu.continuous⟩) L
  let w (p : P) := g (u p.val).val
  have hw : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ) ∞ w := by
    intro p
    have ht : ContMDiffAt 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ) ∞ (fun y : T => g y.val) (u p.val) :=
      contMDiffAt_subtype_iff.mpr ((functionOfSection_holomorphic T L s).contMDiffAt
        ((ambientOpen T L).isOpen.mem_nhds ⟨u p.val,p.property,rfl⟩))
    exact contMDiffAt_subtype_iff.mpr (ht.comp p.val (hu p.val))
  obtain ⟨a,ha⟩ := Montel.regular_iff.mpr hw
  exact ⟨a,fun x => (congrFun ha x).trans
    (functionOfSection_value T L (E := Fin n → ℂ) s ⟨u x.val,x.property⟩)⟩

abbrev manifoldImage (q : ℕ) (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)) :=
  ((direct (manifoldMap hu).ringMap).rightDerived q).obj M

variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable [T2Space X] [SecondCountableTopology D] [T2Space Y]

include hu in
theorem manifold_vanishing (hf : IsProperMap u) (p : T) :
    ∃ (U : Opens T) (m : ℕ), p ∈ U ∧
      ∀ {M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)},
        Coherent _ M → ∀ q : ℕ, m ≤ q → IsZero (Open.restrict U (manifoldImage hu q M)) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact proper_vanishing (manifoldMap hu) (manifold_atlas T) (manifold_atlas D) hf p

end

abbrev Point := (⊤ : Opens (Fin 0 → ℂ))

variable [ChartedSpace (Fin d → ℂ) X] (D : Opens X)

def projection : Map (manifold (Fin d → ℂ) D) (manifold (Fin 0 → ℂ) Point)
    (TopCat.ofHom (X := D) (Y := Point) ⟨fun _ => ⟨0,trivial⟩,continuous_const⟩) :=
  manifoldMap (u := fun _ : D => (⟨0,trivial⟩ : Point)) contMDiff_const

theorem compact_grauert [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [T2Space X]
    [CompactSpace D] [SecondCountableTopology D] (q : ℕ) :
    Coherent (structureSheaf (E := Fin 0 → ℂ) Point)
      (((direct (projection (d := d) D).ringMap).rightDerived q).obj
        (SheafOfModules.unit (structureSheaf (E := Fin d → ℂ) D))) := by
  let _ : Nonempty Point := ⟨⟨0,trivial⟩⟩
  exact Compact.manifold_coherent (projection D) manifold_calculus q

end Oka.Grauert
