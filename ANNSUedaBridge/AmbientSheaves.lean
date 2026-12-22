module

public import ANNSUedaBridge.AmbientLocal

/-! # ANNS IV.6.9. The two inverse-image sheaves. -/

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


open Topology ANNS.ChapterIV.GermCohomology
open ANNS.ChapterIV.GermCohomology.Realization
namespace AnalyticGerm
variable {D W : Opens X} {U : Opens C}

abbrev holomorphic (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] := functions (IsInducing.id (X := X))

abbrev convergent (C : Set X) := functions (IsInducing.subtypeVal (t := C))

def sectionOf (D : Opens X) (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f D) :
    (holomorphic X).group D :=
  ⟨fun p => Main.scalarPointGerm D D.isOpen f hf p.val p.property,
    fun p => ⟨D,D.isOpen,p.property,f,hf,fun _ _ => rfl⟩⟩

def unitOf (D : Opens X) (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f D)
    (hn : ∀ x ∈ D, f x ≠ 0) : (ambient X).group D :=
  ⟨fun p => Additive.ofMul (Line.unitGerm D D.isOpen f hf hn p.val p.property),
    fun p => ⟨D,D.isOpen,p.property,f,hf,fun _ _ => rfl⟩⟩

/-- The inverse image of the ambient sheaf of functions. -/
def additive (C : Set X) :
    Realization (X := TopCat.of X) (Z := C) (holomorphic X).sheaf (convergent C) :=
  ofLocal (holomorphic X) (convergent C)
    (fun a b _ _ _ => separated a.property b.property) (fun a => restrict a.property C)
    (by
      intro U a p
      obtain ⟨T,ht,hp,f,hf,he⟩ := (show Regular Subtype.val a.val from a.property) p
      obtain ⟨D,i,j,k⟩ := replaceDomain p ht hp
      exact ⟨D,i,j,sectionOf D f (hf.mono k),fun q =>
        (he ⟨q.val,j q.property⟩ (k q.property)).symm⟩)

/-- The inverse image of the multiplicative group of ambient units. -/
def multiplicative (C : Set X) :
    Realization (X := TopCat.of X) (Z := C) (ambient X).sheaf (along C) :=
  ofLocal (ambient X) (along C) (by
      intro D W a b x hx hy e
      have h := separated (a := fun p : D => (a.val p).toMul.val)
        (b := fun p : W => (b.val p).toMul.val) a.property b.property (hx := hx) (hy := hy)
          (congrArg (fun t : Star x => t.toMul.val) e)
      exact h.mono fun _ he i j => Additive.toMul.injective (Units.ext (he i j)))
    (fun {D} a => restrict (a := fun p : D => (a.val p).toMul.val) a.property C)
    (by
      intro U a p
      obtain ⟨T,ht,hp,f,hf,hn,he⟩ :=
        (show Invertible Subtype.val a.val from a.property).near p
      obtain ⟨D,i,j,k⟩ := replaceDomain p ht hp
      exact ⟨D,i,j,unitOf D f (hf.mono k) (fun x hx => hn x (k hx)),
        fun q => Additive.toMul.injective (he ⟨q.val,j q.property⟩ (k q.property)).symm⟩)

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
