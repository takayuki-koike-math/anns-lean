module

public import ANNSUeda.LineAtlas
public import UedaTypeLinearization.Formal.PicardClassCriteria

/-! # ANNS IV.6.1, IV.7.3. Holomorphic units in the formal completion of a surface. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line
variable {J : Type} {U : J → Set X} (P : Line U)

def patches (C : Set X) (i : J) : Opens C := Conormal.centerOpen C (U i) (P.isOpen i)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem covers_patches (hc : C ⊆ ⋃ i, U i) (p : C) : ∃ i, p ∈ P.patches C i := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc p.property)
  exact ⟨i,hi⟩

def unitGerm (B : Set X) (ho : IsOpen B) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f B)
    (hne : ∀ x ∈ B, f x ≠ 0) (p : X) (hp : p ∈ B) : (Stalk p)ˣ :=
  Units.mkOfMulEqOne (Main.scalarPointGerm B ho f hf p hp)
    (Main.scalarPointGerm B ho (fun x => (f x)⁻¹) (hf.inv₀ hne) p hp) (by
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      change ∀ᶠ y in 𝓝ˢ ({p} : Set X), f y * (f y)⁻¹ = 1
      rw [nhdsSet_singleton]
      filter_upwards [ho.mem_nhds hp] with y hy
      exact mul_inv_cancel₀ (hne y hy))

def family (V : Opens C) (B : Set X) (ho : IsOpen B) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f B)
    (hne : ∀ x ∈ B, f x ≠ 0) (hs : ∀ p : V, (p.val : X) ∈ B) :
    GermUnitFamily (E := ℂ × ℂ) C V where
  value p := unitGerm B ho f hf hne p.val (hs p)
  locally_represented p := ⟨B,ho,hs p,f,hf,hne,fun _ _ => rfl⟩

def overlap (C : Set X) (i j : J) :
    GermUnitFamily (E := ℂ × ℂ) C (P.patches C i ⊓ P.patches C j) :=
  family _ (U i ∩ U j) ((P.isOpen i).inter (P.isOpen j)) (P.g i j)
    (P.hol i j) (P.ne i j) (fun p => p.property)

def coefficient (i j : J) (p : X) (hp : p ∈ U i ∩ U j) : Stalk p :=
  Main.scalarPointGerm _ ((P.isOpen i).inter (P.isOpen j)) (P.g i j) (P.hol i j) p hp

theorem coefficient_law (i j k : J) (p : X) (hp : p ∈ U i ∩ U j ∩ U k) :
    P.coefficient i j p hp.1 * P.coefficient j k p ⟨hp.1.2,hp.2⟩ =
      P.coefficient i k p ⟨hp.1.1,hp.2⟩ := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({p} : Set X), P.g i j y * P.g j k y = P.g i k y
  rw [nhdsSet_singleton]
  filter_upwards [(((P.isOpen i).inter (P.isOpen j)).inter (P.isOpen k)).mem_nhds hp]
    with y hy
  exact P.law i j k y hy

end Line

end
end ANNS.ChapterIV.SmoothCurve
