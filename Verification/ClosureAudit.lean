import ANNS.ChapterIII
import Lean

/-!
A check for the Chapter III modules. Adapted from the ANNS v0.52.0 audit.

    lake env lean -DwarningAsError=true path/to/ClosureAudit.lean

The allowlist test below reads kernel constants directly, including proof bodies.
It does not call the standard axiom collector until the final diagnostic comparison.
It includes references from an inductive declaration to its constructors and follows
all cycles to the least fixed point. This counts syntactic dependencies, even those
that could be eliminated by choosing a different term. No files are written.
-/

open Lean Elab Command

namespace ChapterIIIAudit

private def belongsToProject (env : Environment) (k : Name) : Bool :=
  match env.getModuleIdxFor? k with
  | some i => (`ANNS.ChapterIII).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

private def dependencies (v : ConstantInfo) : Array Name :=
  let t := v.type.getUsedConstants
  match v with
  | .defnInfo a => t ++ a.value.getUsedConstants
  | .thmInfo a => t ++ a.value.getUsedConstants
  | .opaqueInfo a => t ++ a.value.getUsedConstants
  | .inductInfo a => t ++ a.ctors.toArray
  | _ => t

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def tag (n : Name) : Nat := 2 ^ allowed.idxOf n

private def showSet (m : Nat) : Array Name :=
  allowed.filter fun n => m &&& tag n != 0

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let roots := env.constants.fold (init := #[]) fun acc k _ =>
    if belongsToProject env k then acc.push k else acc
  if roots.isEmpty then throwError "No project declarations found."
  let mut pending := roots.qsort Name.lt
  let mut ids : Std.HashMap Name Nat := {}
  for k in pending do
    ids := ids.insert k ids.size
  let mut parents := Array.replicate pending.size (#[] : Array Nat)
  let mut sources : Array (Nat × Nat) := #[]
  let mut i : Nat := 0
  let mut edges : Nat := 0
  while i < pending.size do
    let k := pending[i]!
    let some v := kernel.find? k | throwError m!"Could not resolve {k}"
    if ids[k]! != i then throwError m!"Index mismatch for {k}"
    if let .axiomInfo _ := v then
      unless allowed.contains k do throwError m!"Unexpected axiom {k}"
      sources := sources.push (i,tag k)
    let mut seen : Std.HashSet Name := {}
    for dep in dependencies v do
      if dep == k || seen.contains dep then continue
      seen := seen.insert dep
      if !ids.contains dep then
        ids := ids.insert dep pending.size
        pending := pending.push dep
        parents := parents.push #[]
      parents := parents.modify ids[dep]! (·.push i)
      edges := edges + 1
    i := i+1
  let mut closure := Array.replicate pending.size (0 : Nat)
  for (root,bit) in sources do
    let mut queue := #[root]
    closure := closure.set! root (closure[root]! ||| bit)
    let mut pos := 0
    while pos < queue.size do
      let here := queue[pos]!
      for j in parents[here]! do
        if closure[j]! &&& bit == 0 then
          closure := closure.set! j (closure[j]! ||| bit)
          queue := queue.push j
      pos := pos+1
  let mut different : Nat := 0
  let mut checked : Nat := 0
  for k in roots.qsort Name.lt do
    if !(`ANNS.ChapterIII).isPrefixOf k then continue
    let original ← collectAxioms k
    let mut standard : Nat := 0
    for n in original do
      unless allowed.contains n do throwError m!"Unexpected standard result for {k}: {n}"
      standard := standard ||| tag n
    let complete := closure[ids[k]!]!
    if standard &&& complete != standard then
      throwError m!"Unexplained standard dependency for {k}"
    if standard != complete then
      different := different+1
      logInfo m!"DIFFERENCE {k} standard {showSet standard} graph {showSet complete}"
    checked := checked+1
  logInfo m!"CLOSURE_OK roots={roots.size} reachable={pending.size} edges={edges} namespace={checked} differences={different}"
  logInfo m!"ALLOWED_ONLY {sources.map fun e => pending[e.1]!}"

end ChapterIIIAudit
