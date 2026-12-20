module

import Lean
import Lean.Replay

/-!
Replay the entire project with Lean's kernel in a fresh environment
that contains only its external dependencies. Include both the solution
and the supplementary results. This uses the same kernel as the build.
-/

open Lean

private def proofModule (n : Name) : Bool :=
  (`Connected).isPrefixOf n || (`Six).isPrefixOf n || n == `Solution

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- The private part includes the actual proof terms.
  let full ← importModules #[{ module := `Solution }] {}
    (level := .private)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut deps : NameSet := {}
  let mut count := 0
  let mut helpers : NameSet := {}
  let expected := [`Six.fastFact._unsafe_rec, `Six.groupsN._unsafe_rec,
    `Six.rootGuess._unsafe_rec, `Six.rowOK._unsafe_rec, `Six.blockOK._unsafe_rec]
  for mod in full.header.modules, data in full.header.moduleData do
    if mod.module == `Challenge then throw <| IO.userError "Proof imports Challenge"
    if !proofModule mod.module then continue
    unless mod.hasData && mod.importAll && data.isModule do
      throw <| IO.userError s!"Missing full module data for {mod.module}"
    IO.println s!"Module {mod.module}"
    count := count + 1
    for imp in data.imports do
      if !proofModule imp.module then deps := deps.insert imp.module
    for ci in data.constants do
      -- The compiler produces an execution helper for recursive definitions.
      -- These are absent from the fresh environment. The logical recursive
      -- declarations and *every* proof must replay without any such helper.
      if (ci.isUnsafe || ci.isPartial) && !ci.isTheorem && expected.contains ci.name then
        helpers := helpers.insert ci.name
        IO.println s!"Compiler-only recursion helper: {ci.name}"
        continue
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsupported declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project postulate {ci.name}"
      decls := decls.insert ci.name ci
  for helper in expected do
    unless helpers.contains helper && decls.contains helper.getPrefix do
      throw <| IO.userError s!"Recursion helper has no matching definition: {helper}"
  let imports := deps.toList.toArray.map fun n => ({ module := n } : Import)
  let base ← importModules imports {} (level := .private)
  for mod in base.header.moduleNames do
    if proofModule mod || mod == `Challenge then
      throw <| IO.userError s!"Unexpected project import {mod}"
  IO.println s!"Project modules: {count}. Distinct declarations: {decls.size}."
  IO.println "Replaying declarations in a fresh dependency environment..."
  let checked ← base.toKernelEnv.replay decls
  for (n, ci) in decls do
    unless (checked.find? n).isSome && !base.contains n do
      throw <| IO.userError s!"Failed to replay {n}"
    if ci.isTheorem && !isPrivateName n && !n.isInternal then
      IO.println s!"  OK  {n}"
  IO.println "Kernel replay passed."
