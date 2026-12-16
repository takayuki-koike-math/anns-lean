module

public import ANNS.ChapterII.ContinuousAtlasClassification
public import ANNS.ChapterII.TopologicalComparisonSheaf

/-! # ANNS II.3.86 and I.7.37. Agreement of the two logarithmic cocycles

Our lift uses exp(2πiz). The II.3.79 comparison is applied to the actual
integer-valued cocycle of I.7.37, including its sign and repeated indices.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

namespace ANNS.ChapterII.ContinuousAtlas
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
attribute [local instance] has_ext

variable {X : TopCat.{0}} {ι κ τ : Type} {U : ι → Opens X} {V : κ → Opens X}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {P : LineClass.Good X ι} {c : LineClass.Data P} {n : LineClass.Cycles P}

def logs (c : LineClass.Data P) (L : ι → ι → X → ℂ)
    (hL : ∀ i j, ContinuousOn (L i j) (P.U i ∩ P.U j)) :
    A (scalars X) (opens c.cocycle) 1 :=
  fun t ↦ ⟨fun x ↦ L (t 0) (t 1) x.val,
    (hL _ _).comp_continuous continuous_subtypeVal (fun x ↦ ⟨x.property 0,x.property 1⟩)⟩

theorem logarithm_lift (h : LineClass.Rep c n) :
    ∃ f : A (scalars X) (opens c.cocycle) 1,
      cm _ (exponential X) 1 f = edges c.cocycle ∧
      cm _ (incl X) 2 (toSections (opens c.cocycle) ℤ 2 n.val) =
        d (scalars X) (opens c.cocycle) 1 f := by
  obtain ⟨L,hL,hE,hn⟩ := h
  refine ⟨logs c L hL,?_,?_⟩
  · funext t
    apply Subtype.ext
    funext x
    exact congrArg Additive.ofMul (hE _ _ x.val (x.property 0) (x.property 1))
  · funext t
    obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
      ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
    let W := meet (opens c.cocycle) ![i,j,k]
    have f : W ≤ opens c.cocycle i := fun _ hx ↦ hx 0
    have g : W ≤ opens c.cocycle j := fun _ hx ↦ hx 1
    have u : W ≤ opens c.cocycle k := fun _ hx ↦ hx 2
    apply Subtype.ext
    funext x
    let v := fun z : (continuousValues X ℂ).group W ↦ z.val x
    refine Eq.trans ?_ (congrArg v
      (OrderedCech.delta_one _ _ (logs c L hL) i j k f g u)).symm
    let t' : CechCochains.Tuple P.U 2 := tupleAt (U := opens c.cocycle) ![i,j,k] x
    have e : LineClass.tripleAt n.val i j k = n.val t' := LineClass.tripleAt_tuple n.val t'
    exact (congrArg ((↑) : ℤ → ℂ) e.symm).trans
      (hn i j k x.val (f x.property) (g x.property) (u x.property)).symm

theorem chern_rep [T2Space X] [ParacompactSpace X] (h : LineClass.Rep c n) :
    kappa (GX X ℤ) 2 (total c.cocycle)
      (toCech (opens c.cocycle) ℤ 2 (LineClass.toH n)) = chern c.cocycle := by
  obtain ⟨f,hf,he⟩ := logarithm_lift h
  obtain ⟨a,ha,h₁,h₂⟩ := firstChern_log (total c.cocycle) (edges c.cocycle)
    (closed c.cocycle) f hf
  have : Mono (incl X) := (sequence_exact X).mono_f
  have eq := cm_mono (opens c.cocycle) (incl X) 2 (he.trans h₁.symm)
  exact (congrArg (kappa (GX X ℤ) 2 (total c.cocycle))
    (cl_eq_mk _ _ (TopologicalComparison.closed (U := opens c.cocycle) (G := ℤ) (n := 2) n)
      ha eq)).trans h₂

end ANNS.ChapterII.ContinuousAtlas
