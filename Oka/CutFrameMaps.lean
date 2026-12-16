module

public import Oka.CutFrames

/-! Continuity and compatibility of the maps in a local finite resolution. Each topology need only support multiplication and restriction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer SiteSections
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {M : SheafOfModules.{0} A.R}
variable {U V W L D : Opens X} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {g : I → Sec M U} {t : J → Row A.R I V} {i : V ≤ U}
open Montel
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (sm : Smooth A) (T : Topologies A M)



def Topologies.profile (U : Opens X) : Profile sm U (Sec M U) := by
  let _ := (T.S U).metric
  let _ := (T.S U).real
  have e (r : ℝ) (x : Sec M U) : r • x = Compact.scalar sm U r • x :=
    T.real _ _ (Compact.ev_scalar sm r) x
  refine ⟨T.S U,e,T.mul U,T.probe U,⟨?_,T.joint U⟩⟩
  intro j r x hr
  rw [← e]
  exact T.norm _ _ _ _ hr

namespace Frame

theorem combine_cont (g : I → Sec M U) (m : L ≤ U) (P : Profile sm L (Sec M L)) :
    ((hol sm L).pi I).cont P.S (combine g m) := by
  let _ := (hol sm L).metric
  let _ := P.S.metric
  let _ := P.S.add
  change Continuous (fun a : Row A.R I L => ∑ j, a j • rst M m (g j))
  apply continuous_finsetSum
  intro j _
  exact (show Continuous _ from smul_cont (holScalars sm) P (rst M m (g j))).comp
    (continuous_apply j)

theorem combine_linear (g : I → Sec M U) (m : L ≤ U) (P : Profile sm L (Sec M L)) :
    ((hol sm L).pi I).linear P.S (combine g m) := by
  let _ := (hol sm L).real
  let _ := P.S.real
  intro r x
  rw [P.real]
  exact lin_smul g m x (Compact.scalar sm L r)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem combine_compatible (g : I → Sec M U) (m : V ≤ U) (j : L ≤ V) (s : Coeff A.R V) :
    Compatible ((coeffAxis s j).pi I) (termAxis M s j)
      (combine g m) (combine g (j.trans m)) := by
  refine ⟨fun a => lin_smul g m a s,?_⟩
  intro n a
  change lin g _ ((ρ A.R j s ^ n) • cut j a) = (ρ A.R j s ^ n) • rst M j (lin g m a)
  rw [lin_smul,lin_cut]

variable (F : Frame A M D)

theorem exact_first (h : Coherent A.R M) (H : SteinOpen A L) (m : L ≤ D) :
    ExactPair ((hol sm L).pi F.J) ((hol sm L).pi F.I) (T.S L) (F.q m) (F.r m) :=
  ⟨combine_cont sm (rowSections F.t) (F.j m) ((holProfile sm L).pi F.I),
    combine_linear sm (rowSections F.t) (F.j m) ((holProfile sm L).pi F.I),
    combine_cont sm F.g (F.z m) (T.profile sm L),
    combine_linear sm F.g (F.z m) (T.profile sm L),
    comp_zero F.first (F.j m),F.exact_one h H m⟩

theorem exact_second (h : Coherent A.R (SheafOfModules.unit A.R)) (H : SteinOpen A L) (m : L ≤ D) :
    ExactPair ((hol sm L).pi F.K) ((hol sm L).pi F.J) ((hol sm L).pi F.I) (F.f m) (F.q m) :=
  ⟨combine_cont sm (rowSections F.b) (m.trans F.l) ((holProfile sm L).pi F.J),
    combine_linear sm (rowSections F.b) (m.trans F.l) ((holProfile sm L).pi F.J),
    combine_cont sm (rowSections F.t) (F.j m) ((holProfile sm L).pi F.I),
    combine_linear sm (rowSections F.t) (F.j m) ((holProfile sm L).pi F.I),
    comp_zero F.second (m.trans F.l),F.exact_two h H m⟩

include sm F in
theorem division (ha : Coherent A.R (SheafOfModules.unit A.R)) (h : Coherent A.R M)
    {d : ℕ} (dim : EmbeddingDimensionLE A d) (H : SteinOpen A U) (H' : SteinOpen A L)
    (m : U ≤ D) {k : L ≤ U} {s : Coeff A.R U} (e : OpenCut A s k) :
    Graph (T.S U) (T.S L) (termAxis M s k) := by
  have gr := hol_graph sm e H (sub_dimension dim U)
  have tot := hol_total sm e
  exact graph_cokernel (gr.pi F.K) (gr.pi F.J) (gr.pi F.I) (tot.pi _) (tot.pi _)
    (F.exact_second sm ha H m) (F.exact_second sm ha H' (k.trans m))
    (F.exact_first sm T h H m) (F.exact_first sm T h H' (k.trans m))
    (combine_compatible (rowSections (A := A) F.b) (m.trans F.l) k s)
    (combine_compatible (rowSections (A := A) F.t) (F.j m) k s)
    (combine_compatible F.g (F.z m) k s)
    (F.surj h H m) (F.surj h H' (k.trans m))

end Frame

end Oka.Grauert.Cut
