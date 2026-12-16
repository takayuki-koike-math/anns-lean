module

public import ANNS.ChapterII.FlatChernNatural
public import ANNS.ChapterII.AnnulusBoundaryWinding

/-! # ANNS Exercise II.2, II.3.86. The global logarithm obstruction is contravariant on all spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.UnitBoundary

open ANNS.LineClass ANNS.AlgebraicTopology OrderedCech OrderedCech.Comparison
open OrderedCech.TopologicalComparison OrderedCech.Comparison.BaseMap
open ExponentialSequence ContinuousAtlas
attribute [local instance] has_ext
variable {X Y : TopCat.{0}}

abbrev globals (X : TopCat.{0}) := S (units X).obj ⊤

def unitSection (g : C(X,ℂˣ)) : globals X :=
  ⟨fun x ↦ Additive.ofMul (g x.val),g.continuous.comp continuous_subtypeVal⟩

def δ (g : C(X,ℂˣ)) : Hs (GX X ℤ) 1 :=
  connectingS (sequence_exact X) 0 ((atTop (units X)).symm (unitSection g))

theorem pull (f : Y ⟶ X) (g : C(X,ℂˣ)) :
    pullConstant f ℤ 1 (δ g) = δ (g.comp f.hom) := by
  unfold δ
  rw [pull_exp,pullSheaf_section]
  rfl

theorem mul (g h : C(X,ℂˣ)) : δ (g*h) = δ g + δ h := by
  have he : unitSection (g*h) = unitSection g + unitSection h := rfl
  rw [δ,he,map_add,map_add]
  rfl

theorem zero_iff (g : C(X,ℂˣ)) :
    δ g = 0 ↔ ∃ L : C(X,ℂ), ∀ x, Exp (L x) = g x := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_equiv₀_exact₃ (sequence_exact X)
      (isTerminalTop (α := Opens X)) (unitSection g) h
    let l : C(X,ℂ) := ⟨fun x ↦ b.val ⟨x,trivial⟩,
      (show Continuous b.val from b.property).comp
        (show Continuous (fun x : X ↦ (⟨x,trivial⟩ : (⊤ : Opens X))) from
          continuous_id.subtype_mk _)⟩
    exact ⟨l,fun x ↦ congrArg (fun s : globals X ↦ (s.val ⟨x,trivial⟩).toMul) hb⟩
  · rintro ⟨l,hl⟩
    let b : S (scalars X).obj ⊤ :=
      ⟨fun x ↦ l x.val,l.continuous.comp continuous_subtypeVal⟩
    have h : (sequence X).g.hom.app (op ⊤) b = unitSection g :=
      Subtype.ext (funext fun x ↦ congrArg Additive.ofMul (hl x.val))
    rw [δ,← h]
    refine Eq.trans ?_ (connectingS_zero (sequence_exact X) ((atTop (scalars X)).symm b))
    exact congrArg (connectingS (sequence_exact X) 0)
      (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X)) (sequence X).g b).symm

theorem holomorphic (f : AnnularExponential.HU) :
    δ (X := AnnularExponential.base) (AnnularExponential.holomorphicMap f) =
      AnnularExponential.delta f := AnnularExponential.delta_forget f

end ANNS.ChapterII.UnitBoundary
