module

public import ANNSUedaBridge.RossiMap
public import ANNSUedaBridge.RossiCech

/-! # ANNS IV.6.15. Using the unit module of III.2.188 as the scalar abelian sheaf -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
namespace RossiTest
attribute [local instance] has_ext
variable {R : LocRingSpC} {I : Type} {B : I → Opens R.space} {U V : Opens R.space}

abbrev scalars (R : LocRingSpC) := SheafOfModules.unit (structureSheaf R)
abbrev O (R : LocRingSpC) : AbSheaf (TopCat.of R.space) :=
  (SheafOfModules.toSheaf (structureSheaf R)).obj (scalars R)

theorem cut (i : U ≤ V) (s : Ringed.Sections R.space V) (x : U) :
    R.value x (res (O R).obj i s) = R.value (U:=V) ⟨x.val,i x.property⟩ s :=
  R.value_res i s x

def vertex (b : A (O R) B 0) (i : I) : Ringed.Sections R.space (B i) :=
  point (O R).obj B b i le_rfl

theorem vertex_pt (b : A (O R) B 0) (w : Fin 1 → I)
    (p : meet (X := TopCat.of R.space) B w) :
    R.value p (b w) = R.value (U := B (w 0)) ⟨p.val,p.property 0⟩ (vertex b (w 0)) := by
  obtain ⟨i,rfl⟩ : ∃ i, w = fun _ => i := ⟨w 0, by funext r; fin_cases r; rfl⟩
  exact (cut (R:=R) (V:=meet (X:=TopCat.of R.space) B (fun _ : Fin 1 => i))
    (U:=B i) (fun _ h _ => h) (b fun _ => i) ⟨p.val,p.property 0⟩).symm

def liftZero (b : ∀ i,Ringed.Sections R.space (B i)) : A (O R) B 0 :=
  fun t => res (O R).obj (show meet (X:=TopCat.of R.space) B t ≤ B (t 0) from fun _ h => h 0) (b (t 0))

theorem vertex_lift (b : ∀ i,Ringed.Sections R.space (B i)) (i : I) :
    vertex (R:=R) (B:=B) (liftZero (R:=R) (B:=B) b) i = b i := by
  unfold vertex point part liftZero
  rw [res_res,res_id]

end RossiTest
end
end ANNS.ChapterIV.JetTopology
