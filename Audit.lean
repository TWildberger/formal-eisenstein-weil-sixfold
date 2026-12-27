/-
  Compile-Time Axiom, `0 Nat subtraction`, & Challenge/Solution Parity Audit (`Audit.lean`)
  for Worker 20C (`w20c_formal_eisenstein_weil_sixfold`).
  Palomar v0.4 `module` header compatible; enforces choice-free pure-`Init` foundations
  (`permittedAxioms = [propext, Quot.sound]`, `0 sorryAx`, `0 Classical.choice`,
  `0 Lean.ofReduceBool`, `0` Nat subtraction).
-/
module

import all Solution
public meta import Lean

@[expose] public section

open Lean

def expectedTheorems : List Name :=
  [ `EisensteinWeilSixfoldSpec.plucker6_dim_924_and_plucker2_dim_66
  , `EisensteinWeilSixfoldSpec.eisenstein_cm_order3_and_scaled_complex_structure_sq_neg3
  , `EisensteinWeilSixfoldSpec.weil6_primitive_unimodular_saturation_and_dual_metrics
  , `EisensteinWeilSixfoldSpec.weil6_hodge_33_and_wave18_t6_negation_failure
  , `EisensteinWeilSixfoldSpec.gram_and_cup_isometries_and_euclidean_dot_failure
  , `EisensteinWeilSixfoldSpec.ns_eisenstein_rank18_saturated_integral_basis
  , `EisensteinWeilSixfoldSpec.universal_dual_metric_divisor_triple_orthogonality
  , `EisensteinWeilSixfoldSpec.split_cm_divisor_and_t6_fixed_non_orthogonality_counterwitness
  , `EisensteinWeilSixfoldSpec.eisenstein_matrix_and_216_unit_graph_threefolds_are_hodge_33
  , `EisensteinWeilSixfoldSpec.signed_eisenstein_graph_polarization_realizes_8_wA_and_8_wB
  , `EisensteinWeilSixfoldSpec.modular_dual_functional_integral_nonsaturation
  , `EisensteinWeilSixfoldSpec.mutant_signatures_5_1_and_4_2_fail_hodge_3_3_rejected
  , `EisensteinWeilSixfoldSpec.mutant_t6_invariance_or_dropping_cm_fails_orthogonality_rejected
  ]

def permittedAxioms : List Name :=
  [`propext, `Quot.sound]

-- Compile-time kernel-elaborated AST type-signature verification of all 13 exported theorems:
section SignatureTypeChecks
open EisensteinWeilSixfoldSpec

private theorem sigCheck1 :
    plucker6Masks.length = 924 ∧ plucker2Masks.length = 66 :=
  plucker6_dim_924_and_plucker2_dim_66

private theorem sigCheck2 :
    (∀ i : Nat, i < 12 →
      T1 (basis1 i) = applyJ1 i ∧
      T1 (T1 (T1 (basis1 i))) = basis1 i ∧
      addExt (addExt (T1 (T1 (basis1 i))) (T1 (basis1 i))) (basis1 i) = []) ∧
    (∀ i : Nat, i < 12 →
      icScaledDeriv33 (basis1 i) = applyIc33_1 i ∧
      icScaledDeriv33 (icScaledDeriv33 (basis1 i)) = scaleExt (-3) (basis1 i)) ∧
    T6 [(4095, 1)] = [(4095, 1)] ∧
    iotaPlusExt [(4095, 1)] = [(4095, 1)] :=
  eisenstein_cm_order3_and_scaled_complex_structure_sq_neg3

private theorem sigCheck3 :
    coeffOf 1365 wA = 1 ∧
    coeffOf 1365 wB = 0 ∧
    coeffOf 1366 wA = 0 ∧
    coeffOf 1366 wB = -1 ∧
    (∀ (k : Int) (u : ExtForm), scaleExt k u = wA → k = 1 ∨ k = -1) ∧
    (∀ (k : Int) (u : ExtForm), scaleExt k u = wB → k = 1 ∨ k = -1) ∧
    (∀ (n a b : Int) (u : ExtForm),
      scaleExt n u = addExt (scaleExt a wA) (scaleExt b wB) →
      (∃ qa : Int, a = n * qa) ∧ (∃ qb : Int, b = n * qb)) ∧
    gramExt wA wA = 486 ∧
    gramExt wB wB = 486 ∧
    gramExt wA wB = 243 ∧
    cupPairing6 wA wA = 18 ∧
    cupPairing6 wB wB = 18 ∧
    cupPairing6 wA wB = 9 ∧
    cupPairing6 wB wA = 9 :=
  weil6_primitive_unimodular_saturation_and_dual_metrics

private theorem sigCheck4 :
    icScaledDeriv33 wA = [] ∧
    icScaledDeriv33 wB = [] ∧
    T6 wA = wA ∧
    T6 wB = wB ∧
    T6 wA ≠ scaleExt (-1) wA ∧
    T6 wB ≠ scaleExt (-1) wB ∧
    iotaPlusExt wA = scaleExt (-1) wA ∧
    iotaPlusExt wB = scaleExt (-1) wB :=
  weil6_hodge_33_and_wave18_t6_negation_failure

private theorem sigCheck5 :
    dotExt fAll6 fAll6 = 1 ∧
    dotExt (T6 fAll6) (T6 fAll6) = 64 ∧
    ¬ (∀ u v : ExtForm, dotExt (T6 u) (T6 v) = dotExt u v) ∧
    (∀ u v : ExtForm, gramExt u v = gramExt v u) ∧
    (∀ u v : ExtForm, gramExt (T6 u) (T6 v) = gramExt u v) ∧
    (∀ u v : ExtForm, cupPairing6 (T6 u) (T6 v) = cupPairing6 u v) ∧
    (∀ u v : ExtForm, T6 (wedgeExt u v) = wedgeExt (T6 u) (T6 v)) ∧
    (∀ u v : ExtForm, gramExt (iotaPlusExt u) (iotaPlusExt v) = gramExt u v) ∧
    (∀ u v : ExtForm, cupPairing6 (iotaPlusExt u) (iotaPlusExt v) = cupPairing6 u v) ∧
    (∀ u v : ExtForm, iotaPlusExt (wedgeExt u v) = wedgeExt (iotaPlusExt u) (iotaPlusExt v)) :=
  gram_and_cup_isometries_and_euclidean_dot_failure

private theorem sigCheck6 :
    (∀ r : Nat, r < 18 →
      icScaledDeriv33 (nsEisensteinBasis r) = [] ∧
      T2 (nsEisensteinBasis r) = nsEisensteinBasis r ∧
      iotaPlusExt (nsEisensteinBasis r) = nsEisensteinBasis r) ∧
    (∀ coeffs : Fin 18 → Int, evalNSEisensteinBasis18 coeffs = [] → ∀ r : Fin 18, coeffs r = 0) ∧
    (∀ d : ExtForm, IsPureCanonical2Form12 d → icScaledDeriv33 d = [] → T2 d = d →
      evalNSEisensteinBasis18 (projectNSEisensteinCoords d) = d) :=
  ns_eisenstein_rank18_saturated_integral_basis

private theorem sigCheck7 :
    (∀ D : ExtForm, iotaPlusExt D = D →
      cupPairing6 D wA = 0 ∧ cupPairing6 D wB = 0 ∧
      gramExt D wA = 0 ∧ gramExt D wB = 0) ∧
    (∀ triples : List (Int × ExtForm × ExtForm × ExtForm),
      (∀ c d1 d2 d3, (c, d1, d2, d3) ∈ triples →
        iotaPlusExt d1 = d1 ∧ iotaPlusExt d2 = d2 ∧ iotaPlusExt d3 = d3) →
      iotaPlusExt (evalTripleLinComb triples) = evalTripleLinComb triples ∧
      cupPairing6 (evalTripleLinComb triples) wA = 0 ∧
      cupPairing6 (evalTripleLinComb triples) wB = 0 ∧
      gramExt (evalTripleLinComb triples) wA = 0 ∧
      gramExt (evalTripleLinComb triples) wB = 0) ∧
    (∀ nsTriples : List (Int × ExtForm × ExtForm × ExtForm),
      (∀ c d1 d2 d3, (c, d1, d2, d3) ∈ nsTriples →
        (IsPureCanonical2Form12 d1 ∧ icScaledDeriv33 d1 = [] ∧ T2 d1 = d1) ∧
        (IsPureCanonical2Form12 d2 ∧ icScaledDeriv33 d2 = [] ∧ T2 d2 = d2) ∧
        (IsPureCanonical2Form12 d3 ∧ icScaledDeriv33 d3 = [] ∧ T2 d3 = d3)) →
      cupPairing6 (evalTripleLinComb nsTriples) wA = 0 ∧
      cupPairing6 (evalTripleLinComb nsTriples) wB = 0 ∧
      gramExt (evalTripleLinComb nsTriples) wA = 0 ∧
      gramExt (evalTripleLinComb nsTriples) wB = 0) ∧
    (∀ idxTriples : List (Int × Nat × Nat × Nat),
      (∀ c r s t, (c, r, s, t) ∈ idxTriples → r < 18 ∧ s < 18 ∧ t < 18) →
      cupPairing6 (evalNSEisensteinTripleIndexComb idxTriples) wA = 0 ∧
      cupPairing6 (evalNSEisensteinTripleIndexComb idxTriples) wB = 0 ∧
      gramExt (evalNSEisensteinTripleIndexComb idxTriples) wA = 0 ∧
      gramExt (evalNSEisensteinTripleIndexComb idxTriples) wB = 0) :=
  universal_dual_metric_divisor_triple_orthogonality

private theorem sigCheck8 :
    icScaledDeriv33 dSplit1 = [] ∧
    icScaledDeriv33 dSplit2 = [] ∧
    icScaledDeriv33 dSplit3 = [] ∧
    T2 dSplit1 ≠ dSplit1 ∧
    addExt (addExt (T2 (T2 dSplit1)) (T2 dSplit1)) dSplit1 = [] ∧
    addExt (addExt (T2 (T2 dSplit2)) (T2 dSplit2)) dSplit2 = [] ∧
    addExt (addExt (T2 (T2 dSplit3)) (T2 dSplit3)) dSplit3 = [] ∧
    icScaledDeriv33 DSplit = [] ∧
    cupPairing6 DSplit wA = 3 ∧
    cupPairing6 DSplit wB = 6 ∧
    gramExt DSplit wA = 81 ∧
    gramExt DSplit wB = 162 ∧
    icScaledDeriv33 DSplitAvg = [] ∧
    T6 DSplitAvg = DSplitAvg ∧
    cupPairing6 DSplitAvg wA = 9 ∧
    gramExt DSplitAvg wA = 243 :=
  split_cm_divisor_and_t6_fixed_non_orthogonality_counterwitness

private theorem sigCheck9 :
    (∀ M : EisensteinMat3, icScaledDeriv33 (eisensteinMatrixGraphClass M) = []) ∧
    (∀ a b c : EisensteinInt,
      eisensteinMatrixGraphClass (diagEisensteinMat3 a b c) =
        eisensteinDiagGraphClass a.1 a.2 b.1 b.2 c.1 c.2) ∧
    (∀ u v w : Fin 6,
      let a := eisensteinUnit6 u
      let b := eisensteinUnit6 v
      let c := eisensteinUnit6 w
      icScaledDeriv33 (eisensteinDiagGraphClass a.1 a.2 b.1 b.2 c.1 c.2) = []) ∧
    coeffOf 63 (eisensteinMatrixGraphClass M_coupled) = 1 ∧
    icScaledDeriv33 (eisensteinMatrixGraphClass M_coupled) = [] ∧
    icScaledDeriv33 naiveUnconjugatedGraph2 ≠ [] :=
  eisenstein_matrix_and_216_unit_graph_threefolds_are_hodge_33

private theorem sigCheck10 :
    (∀ (j : Fin 3) (u : Fin 6),
      let a := eisensteinUnit6 u
      icScaledDeriv33 (eisensteinFactorGraphDiff j.val (j.val + 3) a.1 a.2) = [] ∧
      iotaPlusExt (eisensteinFactorGraphDiff j.val (j.val + 3) a.1 a.2) =
        scaleExt (-1) (eisensteinFactorGraphDiff j.val (j.val + 3) a.1 a.2)) ∧
    eisensteinWeilACycle = scaleExt 8 wA ∧
    eisensteinWeilBCycle = scaleExt 8 wB :=
  signed_eisenstein_graph_polarization_realizes_8_wA_and_8_wB

private theorem sigCheck11 :
    (∃ zA zB : List (Int × Nat),
      evalEisensteinDeltaComb zA = scaleExt 8 wA ∧
      evalEisensteinDeltaComb zB = scaleExt 8 wB) ∧
    cupPairing6 wA dualCupWitnessA = -1 ∧
    cupPairing6 wB dualCupWitnessB = -1 ∧
    gramExt wA dualGramWitnessA = -27 ∧
    gramExt wB dualGramWitnessB = 27 ∧
    (∀ (D : ExtForm) (z : List (Int × Nat)),
      iotaPlusExt D = D →
      (∃ k1 : Int, cupPairing6 (addExt D (evalEisensteinDeltaComb z)) dualCupWitnessA = 8 * k1) ∧
      (∃ k2 : Int, cupPairing6 (addExt D (evalEisensteinDeltaComb z)) dualCupWitnessB = 8 * k2) ∧
      (∃ k3 : Int, gramExt (addExt D (evalEisensteinDeltaComb z)) dualGramWitnessA = 8 * k3) ∧
      (∃ k4 : Int, gramExt (addExt D (evalEisensteinDeltaComb z)) dualGramWitnessB = 8 * k4) ∧
      addExt D (evalEisensteinDeltaComb z) ≠ wA ∧
      addExt D (evalEisensteinDeltaComb z) ≠ wB ∧
      (∀ k : Int,
        addExt D (evalEisensteinDeltaComb z) ≠ scaleExt (2 * k + 1) wA ∧
        addExt D (evalEisensteinDeltaComb z) ≠ scaleExt (2 * k + 1) wB)) :=
  modular_dual_functional_integral_nonsaturation

private theorem sigCheck12 :
    icScaledDeriv51 wA ≠ [] ∧
    icScaledDeriv51 wB ≠ [] ∧
    icScaledDeriv51 (icScaledDeriv51 wA) = scaleExt (-48) wA ∧
    icScaledDeriv51 (icScaledDeriv51 wB) = scaleExt (-48) wB ∧
    icScaledDeriv42 wA ≠ [] ∧
    icScaledDeriv42 wB ≠ [] ∧
    icScaledDeriv42 (icScaledDeriv42 wA) = scaleExt (-12) wA ∧
    icScaledDeriv42 (icScaledDeriv42 wB) = scaleExt (-12) wB :=
  mutant_signatures_5_1_and_4_2_fail_hodge_3_3_rejected

private theorem sigCheck13 :
    ¬ (∀ D : ExtForm, icScaledDeriv33 D = [] → T6 D = D → cupPairing6 D wA = 0) ∧
    ¬ (∀ D : ExtForm, icScaledDeriv33 D = [] → T6 D = D → gramExt D wA = 0) ∧
    ¬ (∀ d1 d2 d3 : ExtForm,
        icScaledDeriv33 d1 = [] → icScaledDeriv33 d2 = [] → icScaledDeriv33 d3 = [] →
        cupPairing6 (wedgeExt d1 (wedgeExt d2 d3)) wA = 0) ∧
    ¬ (∀ d1 d2 d3 : ExtForm,
        icScaledDeriv33 d1 = [] → icScaledDeriv33 d2 = [] → icScaledDeriv33 d3 = [] →
        gramExt (wedgeExt d1 (wedgeExt d2 d3)) wA = 0) :=
  mutant_t6_invariance_or_dropping_cm_fails_orthogonality_rejected

end SignatureTypeChecks

private def extractPublicDefsBlock (src : String) (endMarker : String) : Option String :=
  match src.splitOn "-- PART I:" with
  | [_, rest] =>
    match rest.splitOn endMarker with
    | hd :: _ => some hd
    | [] => none
  | _ => none

private def extractTheoremHeaders (src : String) : List String :=
  match src.splitOn "-- PART V:" with
  | [_, partV] =>
    let chunks := partV.splitOn "\ntheorem "
    match chunks with
    | [] => []
    | _ :: thmChunks =>
      thmChunks.map fun c =>
        match c.splitOn ":=" with
        | sig :: _ => sig
        | [] => c
  | _ => []

#eval show MetaM Unit from do
  let env := (← getEnv).setExporting false
  let mut observedAxioms : List Name := []

  -- 1. Verify all 13 expected theorems exist as `thmInfo` with only permitted axioms
  let mut badReport : List String := []
  for thm in expectedTheorems do
    let some ci := env.find? thm
      | throwError s!"Missing theorem in Solution: {thm}"
    let axs ← collectAxioms thm
    for ax in axs do
      if !permittedAxioms.contains ax then
        let mut culprits : List Name := []
        let solIdx? := env.getModuleIdx? `Solution
        for (cn, cinfo) in env.constants.toList do
          let inSol := match solIdx?, env.getModuleIdxFor? cn with
            | some sI, some cI => sI == cI
            | _, _ => false
          if inSol then
            let cAxs ← collectAxioms cn
            if cAxs.contains ax then
              -- check if all Solution-local dependencies of `cn` are free of `ax` (root culprit!)
              let deps := match cinfo.value? (allowOpaque := true) with
                | some v => v.getUsedConstants.toList
                | none => []
              let mut depHasAx := false
              for d in deps do
                let dInSol := match solIdx?, env.getModuleIdxFor? d with
                  | some sI, some dI => sI == dI
                  | _, _ => false
                if dInSol && d != cn then
                  if (← collectAxioms d).contains ax then
                    depHasAx := true
              if !depHasAx && !culprits.contains cn then
                culprits := culprits ++ [cn]
        badReport := badReport ++ [s!"Forbidden axiom {ax} in {thm} (root Solution culprits: {culprits})"]
      if !observedAxioms.contains ax then
        observedAxioms := observedAxioms ++ [ax]
    match ci with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError s!"Declaration {thm} is not a theorem!"
  if !badReport.isEmpty then
    throwError (String.intercalate "\n" badReport)

  -- 2. Verify 0 occurrences of Nat subtraction across all Solution module declarations
  let forbiddenNatSub : Name := Name.mkStr2 "Nat" "sub"
  let forbiddenNatInstSub : Name := Name.mkStr2 "Nat" "instSub"
  let solModIdx? := env.getModuleIdx? `Solution
  for (cname, ci) in env.constants.toList do
    let inSolMod := match solModIdx?, env.getModuleIdxFor? cname with
      | some sIdx, some cIdx => sIdx == cIdx
      | _, _ => cname.getRoot == `EisensteinWeilSixfoldSpec
    if inSolMod then
      let usedType := ci.type.getUsedConstants
      if usedType.contains forbiddenNatSub || usedType.contains forbiddenNatInstSub then
        throwError s!"Forbidden Nat subtraction in type of {cname}"
      if let some val := ci.value? (allowOpaque := true) then
        let usedVal := val.getUsedConstants
        if usedVal.contains forbiddenNatSub || usedVal.contains forbiddenNatInstSub then
          throwError s!"Forbidden Nat subtraction in value/proof of {cname}"

  -- 3. Verify exact Challenge.lean <-> Solution.lean public definitions & theorem-signature parity
  let challSrc ← IO.FS.readFile "Challenge.lean"
  let solSrc ← IO.FS.readFile "Solution.lean"
  let natSubTok := "Nat." ++ "sub"
  if (challSrc.splitOn natSubTok).length > 1 || (solSrc.splitOn natSubTok).length > 1 then
    throwError "Forbidden Nat subtraction token found in Challenge.lean or Solution.lean source!"

  let some challDefs := extractPublicDefsBlock challSrc "-- ============================================================================\n-- PART V:"
    | throwError "Could not extract PART I..IV block from Challenge.lean"
  let some solDefs := extractPublicDefsBlock solSrc "-- ============================================================================\n-- PRIVATE ALGEBRAIC PROOF ENGINE"
    | throwError "Could not extract PART I..IV block from Solution.lean"
  if challDefs != solDefs then
    throwError "Public definitions block (PART I..IV) mismatch between Challenge.lean and Solution.lean!"

  let challThms := extractTheoremHeaders challSrc
  let solThms := extractTheoremHeaders solSrc
  if challThms.length != expectedTheorems.length then
    throwError s!"Expected {expectedTheorems.length} theorems in Challenge.lean, found {challThms.length}"
  if challThms != solThms then
    throwError "Exported theorem names/signatures mismatch between Challenge.lean and Solution.lean!"

  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} EisensteinWeilSixfoldSpec theorems verified over choice-free pure Init Lean 4.36.0 foundations (axioms={observedAxioms}, 0 sorry, 0 Classical.choice, 0 native_decide, 0 Nat subtraction, Challenge==Solution parity)."
