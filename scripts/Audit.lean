module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Metropolis1953/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the library this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Metropolis1953 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- and those of the required library, in its repository, with
--   find ClusterExpansion ClusterExpansion.lean -name '*.lean' |
--     sed 's/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all ClusterExpansion
import all ClusterExpansion.Defs
import all ClusterExpansion.Graph.Basic
import all ClusterExpansion.Graph.Block
import all ClusterExpansion.Graph.Component
import all ClusterExpansion.Integral.Basic
import all ClusterExpansion.Integral.Bound
import all ClusterExpansion.Integral.Measure
import all ClusterExpansion.Integral.Recursion
import all ClusterExpansion.Series.Convergent
import all ClusterExpansion.Series.Formal
import all ClusterExpansion.Series.Virial
import all ClusterExpansion.Torus.Canonical
import all ClusterExpansion.Torus.GrandCanonical
import all ClusterExpansion.Torus.Limit
import all ClusterExpansion.Torus.Periodization
import all Metropolis1953.Basic.DiscIntersection
import all Metropolis1953.Basic.IntegrableAverages
import all Metropolis1953.Basic.LensPairs
import all Metropolis1953.Basic.RandomMaps
import all Metropolis1953.Basic.Relabelling
import all Metropolis1953.Basic.TripleIntersection
import all Metropolis1953.Calculation.Parameters
import all Metropolis1953.Calculation.Table
import all Metropolis1953.Calculation.Zones
import all Metropolis1953.Defs
import all Metropolis1953.EquationOfState.Canonical
import all Metropolis1953.EquationOfState.Collisions
import all Metropolis1953.EquationOfState.ContactVolume
import all Metropolis1953.EquationOfState.PeriodicSquare
import all Metropolis1953.EquationOfState.Virial
import all Metropolis1953.External.Clausius1870.VirialTheorem
import all Metropolis1953.External.Mayer1940.RigidDisks
import all Metropolis1953.Method.Convergence
import all Metropolis1953.Method.Distance
import all Metropolis1953.Method.Energy
import all Metropolis1953.Method.FiniteStates
import all Metropolis1953.Method.Maxwell
import all Metropolis1953.Method.Minorization
import all Metropolis1953.Method.Moves
import all Metropolis1953.Method.NaiveMonteCarlo
import all Metropolis1953.Method.RigidConvergence
import all Metropolis1953.Method.RigidSpheres
import all Metropolis1953.Solution
import all Metropolis1953.VirialExpansion.ClosedForms
import all Metropolis1953.VirialExpansion.ClusterIntegrals
import all Metropolis1953.VirialExpansion.CompleteDiagram
import all Metropolis1953.VirialExpansion.Diagrams
import all Metropolis1953.VirialExpansion.Equation13

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`, which builds the modules of this
repository and those that they import, and `lake build ClusterExpansion`, which builds the other modules
of the required library.

For every claim of the paper, this prints the axioms its theorems depend on and the results from
prior work (`External/`) that they use. It then checks every declaration of the libraries and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the axiom
`sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every claim to `.lake/route_deps.tsv`: the other claims that its proof
uses, found by following the proof through the helper lemmas of the libraries and stopping at the
theorems of the lists below, together with the label that the docstring of each theorem names in
backticks. `scripts/route_check.py` compares these routes with the results that the paper's proofs
use, `docs/Metropolis1953/paper_routes.tsv`:

    python3 scripts/route_check.py check docs/Metropolis1953/paper_routes.tsv \
      --accept docs/Metropolis1953/route_differences.tsv

The results from prior work are claims that the paper states too, so they are in both lists.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with their labels: the theorems proved in `External/`. The
traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("clausius:virial", ``Metropolis1953.Clausius1870.virial_theorem),
   ("mayer:expansion", ``Metropolis1953.Mayer1940.virial_expansion)]

/-- The claims of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("II:minimum-distance", ``Metropolis1953.isLeast_minDist),
   ("II:one-image", ``Metropolis1953.image_unique),
   ("II:one-image", ``Metropolis1953.tsum_image_eq),
   ("eq:2", ``Metropolis1953.canonicalAverage_eq_phaseSpace),
   ("II:naive", ``Metropolis1953.naive_method),
   ("II:naive-impractical", ``Metropolis1953.noOverlap_le),
   ("II:naive-impractical", ``Metropolis1953.noOverlap_lt),
   ("eq:3", ``Metropolis1953.equation3),
   ("II:chance", ``Metropolis1953.chance),
   ("eq:4", ``Metropolis1953.equation4),
   ("II:reach", ``Metropolis1953.reach),
   ("II:reach-lattice", ``Metropolis1953.latticeMove_ergodic),
   ("II:reach-rigid", ``Metropolis1953.rigid_not_ergodic),
   ("II:interchange", ``Metropolis1953.energy_comp_perm),
   ("II:interchange", ``Metropolis1953.canonicalAverage_comp_perm),
   ("II:symmetric", ``Metropolis1953.displaced_support),
   ("II:symmetric", ``Metropolis1953.displaced_symmetric),
   ("eq:5", ``Metropolis1953.equation5),
   ("eq:6", ``Metropolis1953.equation6),
   ("II:balance", ``Metropolis1953.canonical_balance),
   ("II:canonical", ``Metropolis1953.canonical_limit),
   ("II:canonical-stay", ``Metropolis1953.canonical_limit_needs_stay),
   ("II:canonical-lattice", ``Metropolis1953.lattice_canonical_limit),
   ("II:canonical-stationary", ``Metropolis1953.move_stationary),
   ("II:canonical-space", ``Metropolis1953.convergence),
   ("II:recount", ``Metropolis1953.recount),
   ("II:recount", ``Metropolis1953.recount_pair),
   ("II:recount", ``Metropolis1953.recount_lt),
   ("II:small-steps", ``Metropolis1953.small_steps),
   ("II:large-steps", ``Metropolis1953.large_steps),
   ("II:rigid", ``Metropolis1953.noOverlap_rigidRun),
   ("II:rigid", ``Metropolis1953.run_eq_rigidRun),
   ("II:rigid-canonical", ``Metropolis1953.rigid_convergence),
   ("II:rigid-mean", ``Metropolis1953.rigid_equation4),
   ("clausius:virial", ``Metropolis1953.Clausius1870.virial_theorem),
   ("eq:7", ``Metropolis1953.RigidMotion.totalVirial_eq),
   ("eq:7", ``Metropolis1953.RigidMotion.equation7),
   ("IIIA:maxwell", ``Metropolis1953.phaseAverage_momentum),
   ("IIIA:maxwell", ``Metropolis1953.rigid_momenta),
   ("IIIA:isotropic", ``Metropolis1953.phaseAverage_rotation),
   ("eq:8", ``Metropolis1953.collision_area),
   ("eq:8", ``Metropolis1953.elastic_recoil),
   ("eq:8", ``Metropolis1953.elastic_collision),
   ("eq:8", ``Metropolis1953.equation8),
   ("eq:8", ``Metropolis1953.equation8_mean),
   ("eq:8", ``Metropolis1953.equation8_moving),
   ("eq:9", ``Metropolis1953.equation9),
   ("eq:9", ``Metropolis1953.RigidMotion.internalVirial_eq),
   ("IIIA:kinetic", ``Metropolis1953.phaseAverage_kineticEnergy),
   ("eq:10", ``Metropolis1953.RigidMotion.equation10),
   ("eq:10-canonical", ``Metropolis1953.equation10),
   ("IIIB:lattice", ``Metropolis1953.trigonalLattice_neighbours),
   ("IIIB:lattice", ``Metropolis1953.trigonalLattice_noOverlap),
   ("IIIB:scaling", ``Metropolis1953.configurationIntegral_scaling),
   ("IIIB:scaling", ``Metropolis1953.densityNearContact_scaling),
   ("eq:11", ``Metropolis1953.equation11),
   ("eq:11", ``Metropolis1953.equation11_constant),
   ("IIIB:cell", ``Metropolis1953.unitCell),
   ("IIIB:cell", ``Metropolis1953.unitCell_noOverlap),
   ("eq:12", ``Metropolis1953.existsUnique_inZone),
   ("eq:12", ``Metropolis1953.volume_inZone),
   ("IIIB:half", ``Metropolis1953.half_index),
   ("IIIB:contact", ``Metropolis1953.tendsto_zonePairs),
   ("IIIB:contact", ``Metropolis1953.contact_formula),
   ("IIIB:contact", ``Metropolis1953.figure5),
   ("IV:average", ``Metropolis1953.mean_of_runs),
   ("IV:table", ``Metropolis1953.table_areaRatio),
   ("IV:table", ``Metropolis1953.table_freeVolume),
   ("IV:table", ``Metropolis1953.table_virial),
   ("IV:table", ``Metropolis1953.table_pressure),
   ("mayer:expansion", ``Metropolis1953.Mayer1940.virial_expansion),
   ("eq:13", ``Metropolis1953.equation13),
   ("V:cluster-integrals", ``Metropolis1953.bondedVolume_diameter),
   ("V:cluster-integrals", ``Metropolis1953.bondedVolume_congr),
   ("V:cluster-integrals", ``Metropolis1953.threeParticle_diagram),
   ("V:cluster-integrals", ``Metropolis1953.fourParticle_diagrams),
   ("V:cluster-integrals", ``Metropolis1953.fiveParticle_diagrams),
   ("V:trials", ``Metropolis1953.trials),
   ("V:algebraic", ``Metropolis1953.A33_eq),
   ("V:algebraic", ``Metropolis1953.A44_eq),
   ("V:algebraic", ``Metropolis1953.A45_eq),
   ("eq:14", ``Metropolis1953.equation14),
   ("eq:14", ``Metropolis1953.equation14_C₃),
   ("eq:14", ``Metropolis1953.C₃_eq),
   ("eq:14", ``Metropolis1953.equation14_C₃_exact),
   ("V:ratio", ``Metropolis1953.A46_eq),
   ("V:ratio", ``Metropolis1953.measured_ratio),
   ("eq:14", ``Metropolis1953.equation14_C₄),
   ("V:error", ``Metropolis1953.last_coefficient_error)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Metropolis1953/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Metropolis1953Challenge.canonical_limit,
   ``Metropolis1953Challenge.convergence,
   ``Metropolis1953Challenge.equation4,
   ``Metropolis1953Challenge.rigid_convergence,
   ``Metropolis1953Challenge.rigid_not_ergodic,
   ``Metropolis1953Challenge.equation10,
   ``Metropolis1953Challenge.equation13,
   ``Metropolis1953Challenge.closed_forms,
   ``Metropolis1953Challenge.measured_ratio,
   ``Metropolis1953Challenge.equation14]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Metropolis1953` (`Basic/`, `External/`,
the paper's library and the Solution) or `ClusterExpansion`, but not the Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Metropolis1953).isPrefixOf m || (`ClusterExpansion).isPrefixOf m) && m != `Metropolis1953.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The claims that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of claims themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each claim, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
