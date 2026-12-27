/-
  Solution.lean — Worker 20C (`w20c_formal_eisenstein_weil_sixfold`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Complete Formal Proofs
  (`0 sorry`, `0 Classical.choice`, `0 native_decide`, `0 Nat subtraction`).
-/
module

prelude
public import Init.Data.List.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Fin.Basic
public import Init.Data.Repr
public import Init.Data.Int.Repr
import Init.Omega
import Init.TacticsExtra
import Init.Data.AC
import Init.RCases

@[expose] public section

namespace EisensteinWeilSixfoldSpec

-- ============================================================================
-- PART I: 12-Bit Sparse Exterior Algebra `Λ*(Z^12)` & Dual Pairings (`0 Nat subtraction`)
-- ============================================================================

/-- Canonical sparse exterior form over `Z^12`: strictly-increasing mask list `(mask_12, coeff)`. -/
abbrev ExtForm := List (Nat × Int)

/-- Popcount of a single 2-bit pair `a % 4 ∈ {0, 1, 2, 3}` (`Nat subtraction`-free). -/
def pairPop (a : Nat) : Nat :=
  match a % 4 with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | _ => 2

/-- Recursive popcount over `k` two-bit pairs (`k = 6` gives 12-bit popcount). -/
def popcountPairs : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => pairPop (m % 4) + popcountPairs k (m / 4)

/-- 12-bit popcount on `0 .. 4095` via direct bitwise shifts. -/
def popcount12 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) +
  ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1) + ((m >>> 10) &&& 1) + ((m >>> 11) &&& 1)

/-- Enumerate all `n < bound` having `popcount12 n == 6`. -/
def plucker6MasksRange : Nat → List Nat
  | 0 => []
  | n + 1 =>
    if popcount12 n == 6 then n :: plucker6MasksRange n else plucker6MasksRange n

/-- All `binom(12, 6) = 924` Plücker 6-form basis masks of `Λ^6(Z^12)`. -/
def plucker6Masks : List Nat :=
  plucker6MasksRange 4096

/-- Enumerate all `n < bound` having `popcount12 n == 2`. -/
def plucker2MasksRange : Nat → List Nat
  | 0 => []
  | n + 1 =>
    if popcount12 n == 2 then n :: plucker2MasksRange n else plucker2MasksRange n

/-- All `binom(12, 2) = 66` Plücker 2-form basis masks of `Λ^2(Z^12)`. -/
def plucker2Masks : List Nat :=
  plucker2MasksRange 4096

/-- Bitwise OR on a single 2-bit pair `(a % 4, b % 4)`. -/
def pairOr (a b : Nat) : Nat :=
  match a % 4, b % 4 with
  | 0, r => r
  | r, 0 => r
  | 1, 1 => 1
  | 2, 2 => 2
  | _, _ => 3

/-- Bitwise OR decomposed recursively across `k` two-bit pairs. -/
def orPairs : Nat → Nat → Nat → Nat
  | 0, m1, m2 => m1 ||| m2
  | k + 1, m1, m2 => pairOr (m1 % 4) (m2 % 4) + 4 * orPairs k (m1 / 4) (m2 / 4)

/-- 12-bit mask union (`m1 | m2`). -/
def orMasks12 (m1 m2 : Nat) : Nat :=
  orPairs 6 m1 m2

/-- Intra-pair Koszul wedge sign on `{2j, 2j+1}`: `0` if overlapping, `-1` for `f_j ∧ e_j`, else `+1`. -/
def pairWedgeSign (a b : Nat) : Int :=
  match a % 4, b % 4 with
  | 0, _ => 1
  | _, 0 => 1
  | 1, 2 => 1
  | 2, 1 => -1
  | _, _ => 0

/-- Exact Koszul wedge sign across `k` two-bit pairs (`0` if `m1 & m2 != 0`, else `(-1)^inversions`). -/
def wedgeSignPairs : Nat → Nat → Nat → Int
  | 0, m1, m2 => if (m1 &&& m2) != 0 then 0 else 1
  | k + 1, m1, m2 =>
    let a := m1 % 4
    let b := m2 % 4
    let q1 := m1 / 4
    let q2 := m2 / 4
    let cross : Int := if (popcountPairs k q1 * pairPop b) % 2 == 1 then -1 else 1
    pairWedgeSign a b * cross * wedgeSignPairs k q1 q2

/-- Exact 12-bit Koszul wedge sign on `Λ*(Z^12)`. -/
def wedgeSignMasks12 (m1 m2 : Nat) : Int :=
  wedgeSignPairs 6 m1 m2

/-- Insert `(m, c)` into a mask-sorted sparse `ExtForm`, merging equal masks and dropping zeros. -/
def insertTerm (m : Nat) (c : Int) : ExtForm → ExtForm
  | [] => if c = 0 then [] else [(m, c)]
  | (m0, c0) :: rest =>
    if m < m0 then
      if c = 0 then (m0, c0) :: rest else (m, c) :: (m0, c0) :: rest
    else if m = m0 then
      let s := c + c0
      if s = 0 then rest else (m0, s) :: rest
    else
      (m0, c0) :: insertTerm m c rest

def addExt : ExtForm → ExtForm → ExtForm
  | [], b => b
  | (m, c) :: rest, b => insertTerm m c (addExt rest b)

def scaleExt (s : Int) : ExtForm → ExtForm
  | [] => []
  | (m, c) :: rest => insertTerm m (s * c) (scaleExt s rest)

def wedgeSingleTerm (m1 : Nat) (c1 : Int) : ExtForm → ExtForm
  | [] => []
  | (m2, c2) :: rest =>
    let sgn := wedgeSignMasks12 m1 m2
    insertTerm (orMasks12 m1 m2) (sgn * c1 * c2) (wedgeSingleTerm m1 c1 rest)

def wedgeExt : ExtForm → ExtForm → ExtForm
  | [], _ => []
  | (m1, c1) :: rest, b => addExt (wedgeSingleTerm m1 c1 b) (wedgeExt rest b)

/-- Coefficient extraction summing matching masks (agrees with first-match on canonical `ExtForm`s). -/
def coeffOf (m : Nat) : ExtForm → Int
  | [] => 0
  | (m0, c0) :: rest => (if m = m0 then c0 else 0) + coeffOf m rest

/-- Naive Euclidean coordinate dot product (included to prove it FAILS `J_ω` isometry on Eisenstein sixfolds). -/
def dotExt : ExtForm → ExtForm → Int
  | [], _ => 0
  | (m, c) :: rest, b => c * coeffOf m b + dotExt rest b

/-- Canonical `ExtForm` normalizer and pure 2-form predicate on `Λ^2(Z^12)` (`66` Plücker 2-masks). -/
def normalizeExt : ExtForm → ExtForm
  | [] => []
  | (m, c) :: rest => insertTerm m c (normalizeExt rest)

def IsPureCanonical2Form12 (d : ExtForm) : Prop :=
  normalizeExt d = d ∧ ∀ m c, (m, c) ∈ d → m < 4096 ∧ popcount12 m = 2

/-- Standard basis vector `e_i ∈ Λ^1(Z^12)` (`i = 0..11`; `e_b = basis1 (2*b)`, `f_b = basis1 (2*b+1)`). -/
def basis1 (i : Nat) : ExtForm :=
  [(1 <<< i, 1)]

/-- Topological middle-dimensional intersection cup-product pairing `α ∧ β ∈ Λ^12(Z^12) ≅ Z` (`mask 4095`). -/
def cupPairing6 (u v : ExtForm) : Int :=
  coeffOf 4095 (wedgeExt u v)

/-- Single-block Cauchy-Binet exterior Gram matrix of `G_2 = [[2, -1], [-1, 2]]` (`det G_2 = 3`). -/
def gramPair2 (a b : Nat) : Int :=
  match a % 4, b % 4 with
  | 0, 0 => 1
  | 1, 1 => 2
  | 1, 2 => -1
  | 2, 1 => -1
  | 2, 2 => 2
  | 3, 3 => 3
  | _, _ => 0

/-- Block-factorized Cauchy-Binet Gram kernel across `k` two-bit pairs (`k = 6` for `Z^12`). -/
def gramMasksPairs : Nat → Nat → Nat → Int
  | 0, m1, m2 => if m1 = m2 then 1 else 0
  | k + 1, m1, m2 => gramPair2 (m1 % 4) (m2 % 4) * gramMasksPairs k (m1 / 4) (m2 / 4)

def gramMasks12 (m1 m2 : Nat) : Int :=
  gramMasksPairs 6 m1 m2

def gramSingleMask (m1 : Nat) : ExtForm → Int
  | [] => 0
  | (m2, c2) :: rest => gramMasks12 m1 m2 * c2 + gramSingleMask m1 rest

/-- Exact `J_ω`-invariant Eisenstein Hermitian Gram inner product on `Λ*(Z^12)`. -/
def gramExt : ExtForm → ExtForm → Int
  | [], _ => 0
  | (m1, c1) :: rest, b => c1 * gramSingleMask m1 b + gramExt rest b

-- ============================================================================
-- PART II: Order-3 Eisenstein Operator `J_ω`, Scaled `Ĩ_c`, `ι_+`, & Weil `{wA, wB}`
-- ============================================================================

/-- 1-vector Eisenstein CM operator `J_ω = diag(J_2, ..., J_2)` with `J_2 = [[0, -1], [1, -1]]`:
    `J_ω(e_b) = f_b`, `J_ω(f_b) = -e_b - f_b` (`J_ω(x, y) = (-y, x - y)`, `J_ω^2 + J_ω + I = 0`). -/
def applyJ1 (i : Nat) : ExtForm :=
  if i % 2 == 0 then basis1 (i + 1)
  else
    let b := i / 2
    addExt (scaleExt (-1) (basis1 (2 * b))) (scaleExt (-1) (basis1 (2 * b + 1)))

/-- Push one 2-bit pair `a % 4` through `Λ^* J_2` onto shifted upper-block terms `(4 * qUp, cUp)`. -/
def pushJPairStep (a : Nat) : List (Nat × Int) → ExtForm → ExtForm
  | [], acc => acc
  | (qUp, cUp) :: rest, acc =>
    let tail := pushJPairStep a rest acc
    let base := 4 * qUp
    match a % 4 with
    | 0 => insertTerm base cUp tail
    | 1 => insertTerm (2 + base) cUp tail
    | 2 => insertTerm (1 + base) (-cUp) (insertTerm (2 + base) (-cUp) tail)
    | _ => insertTerm (3 + base) cUp tail

/-- Exterior lift `Λ^* J_ω` on a single term `(m, c)` across `k` two-bit pairs. -/
def liftJMaskPairs : Nat → Nat → Int → ExtForm
  | 0, m, c => insertTerm m c []
  | k + 1, m, c => pushJPairStep (m % 4) (liftJMaskPairs k (m / 4) c) []

/-- Induced exterior automorphism `Λ^* J_ω` on `Λ*(Z^12)` (`T1`, `T2`, `T6`). -/
def liftJExt : ExtForm → ExtForm
  | [] => []
  | (m, c) :: rest => addExt (liftJMaskPairs 6 m c) (liftJExt rest)

def T1 (u : ExtForm) : ExtForm := liftJExt u
def T2 (u : ExtForm) : ExtForm := liftJExt u
def T6 (u : ExtForm) : ExtForm := liftJExt u

/-- Witness 6-form `f_0 ∧ f_1 ∧ f_2 ∧ f_3 ∧ f_4 ∧ f_5` (`mask 2730`) proving Euclidean `dotExt` fails `T6` isometry. -/
def fAll6 : ExtForm :=
  [(2730, 1)]

/-- Prepend fixed lowest 2-bit state `a % 4` to shifted upper-block terms `(4 * qUp, cUp)`. -/
def prependPairExt (a : Nat) : List (Nat × Int) → ExtForm → ExtForm
  | [], acc => acc
  | (qUp, cUp) :: rest, acc =>
    insertTerm ((a % 4) + 4 * qUp) cUp (prependPairExt a rest acc)

/-- Infinitesimal Deligne Hodge bidegree derivation `D_{Ĩ_c} = ∑_b Id ∧ ... ∧ (s_b (I + 2 J_2)) ∧ ... ∧ Id`:
    on block `b` with sign `s_b ∈ {+1, -1}`, `Ĩ_c(e_b) = s_b (e_b + 2 f_b)`, `Ĩ_c(f_b) = s_b (-2 e_b - f_b)`
    (`Ĩ_c^2 = -3 I_12`), acting on `(p, q)` forms by `(p - q)(i √3)`, so `icScaledDeriv pols η = []`
    uniquely characterizes Hodge `(p, p)` (`p = q`), while `D_{Ĩ_c}^2 = -3 (p - q)^2`! -/
def icScaledDerivMask : List Int → Nat → Int → ExtForm
  | [], _, _ => []
  | s :: rest, m, c =>
    let a := m % 4
    let q := m / 4
    let base := 4 * q
    let upper := prependPairExt a (icScaledDerivMask rest q c) []
    match a with
    | 1 => insertTerm (1 + base) (s * c) (insertTerm (2 + base) (2 * s * c) upper)
    | 2 => insertTerm (1 + base) (-2 * s * c) (insertTerm (2 + base) (-s * c) upper)
    | _ => upper

def icScaledDeriv (pols : List Int) : ExtForm → ExtForm
  | [] => []
  | (m, c) :: rest => addExt (icScaledDerivMask pols m c) (icScaledDeriv pols rest)

/-- Block polarities for signature `(3,3)` (`+` on `0,1,2`, `-` on `3,4,5`), `(4,2)`, and `(5,1)`. -/
def icPols33 : List Int := [1, 1, 1, -1, -1, -1]
def icPols42 : List Int := [1, 1, 1, 1, -1, -1]
def icPols51 : List Int := [1, 1, 1, 1, 1, -1]

def icScaledDeriv33 (u : ExtForm) : ExtForm := icScaledDeriv icPols33 u
def icScaledDeriv42 (u : ExtForm) : ExtForm := icScaledDeriv icPols42 u
def icScaledDeriv51 (u : ExtForm) : ExtForm := icScaledDeriv icPols51 u

/-- Explicit 1-vector scaled complex structure `Ĩ_c = (I + 2 J_ω)_+ ⊕ -(I + 2 J_ω)_-` on `Z^12`. -/
def applyIc33_1 (i : Nat) : ExtForm :=
  let s : Int := if i < 6 then 1 else -1
  let b := i / 2
  if i % 2 == 0 then
    addExt (scaleExt s (basis1 (2 * b))) (scaleExt (2 * s) (basis1 (2 * b + 1)))
  else
    addExt (scaleExt (-2 * s) (basis1 (2 * b))) (scaleExt (-s) (basis1 (2 * b + 1)))

/-- Factor-parity lattice involution `ι_+ = (-I_{Z^6_+}) ⊕ (+I_{Z^6_-})` (`det ι_+ = (-1)^6 = +1`):
    on a 2-bit pair `a % 4` of a negated block (`negBlock = true`), degree-1 states `1, 2` get `-1`
    while degree-0 and degree-2 states `0, 3` get `(-1)^0 = (-1)^2 = +1`. -/
def iotaPairSign (negBlock : Bool) (a : Nat) : Int :=
  match negBlock, a % 4 with
  | true, 1 => -1
  | true, 2 => -1
  | _, _ => 1

def iotaMaskSign : List Bool → Nat → Int
  | [], _ => 1
  | negB :: rest, m => iotaPairSign negB (m % 4) * iotaMaskSign rest (m / 4)

def iotaPlusFlags : List Bool := [true, true, true, false, false, false]

def iotaPlusExt : ExtForm → ExtForm
  | [] => []
  | (m, c) :: rest => insertTerm m (iotaMaskSign iotaPlusFlags m * c) (iotaPlusExt rest)

/-- Exterior wedge product over `Λ*(Z^12) ⊗ Z[ω]` (`(A, B)` represents `A + ω B`, `ω^2 = -1 - ω`). -/
def wedgeExtEisenstein (x y : ExtForm × ExtForm) : (ExtForm × ExtForm) :=
  let ac := wedgeExt x.1 y.1
  let bd := wedgeExt x.2 y.2
  let ad := wedgeExt x.1 y.2
  let bc := wedgeExt x.2 y.1
  (addExt ac (scaleExt (-1) bd), addExt (addExt ad bc) (scaleExt (-1) bd))

/-- `J_ω`-eigenfactor `(e_b - ω f_b)` on block `b ∈ {0..5}` (`J_ω(e_b - ω f_b) = ω (e_b - ω f_b)`). -/
def eisensteinWeilFactor (b : Nat) : (ExtForm × ExtForm) :=
  (basis1 (2 * b), scaleExt (-1) (basis1 (2 * b + 1)))

/-- 6-fold Eisenstein exterior expansion `Ω_weil = ⋀_{b=0}^2 (e_b - ω f_b)_+ ∧ ⋀_{b=3}^5 (e_b - ω f_b)_- = wA + ω wB`. -/
def weilEisensteinPair : (ExtForm × ExtForm) :=
  wedgeExtEisenstein
    (wedgeExtEisenstein
      (wedgeExtEisenstein
        (wedgeExtEisenstein
          (wedgeExtEisenstein (eisensteinWeilFactor 0) (eisensteinWeilFactor 1))
          (eisensteinWeilFactor 2))
        (eisensteinWeilFactor 3))
      (eisensteinWeilFactor 4))
    (eisensteinWeilFactor 5)

/-- Primitive (`gcd = 1`) integral Eisenstein Weil `(3,3)` classes `wA, wB ∈ Λ^6(Z^12)`. -/
def wA : ExtForm := weilEisensteinPair.1
def wB : ExtForm := weilEisensteinPair.2

-- ============================================================================
-- PART III: Saturated Rank-18 `NS_{Q(ζ_3)}` Basis & Split-CM Counterwitnesses
-- ============================================================================

/-- Explicit 18-element primitive integral `Z`-basis (`r = 0..17`) of the Eisenstein-Hermitian
    Néron–Severi lattice `NS_{Q(ζ_3)} = {η ∈ Λ^2(Z^12) : icScaledDeriv33 η = [] ∧ T2 η = η}`
    (`9` in `Λ^2(Z^6_+)` + `9` in `Λ^2(Z^6_-)`), engineered so its pivot coordinates form `I_{18}`. -/
def nsEisensteinBasis : Nat → ExtForm
  -- Positive block `Z^6_+` (`b = 0, 1, 2`, coordinates `0..5`): 3 diagonal + 6 off-diagonal
  | 0 => wedgeExt (basis1 0) (basis1 1)
  | 1 => wedgeExt (basis1 2) (basis1 3)
  | 2 => wedgeExt (basis1 4) (basis1 5)
  | 3 => addExt (addExt (wedgeExt (basis1 0) (basis1 2)) (wedgeExt (basis1 1) (basis1 2))) (wedgeExt (basis1 1) (basis1 3))
  | 4 => addExt (addExt (wedgeExt (basis1 0) (basis1 2)) (wedgeExt (basis1 0) (basis1 3))) (wedgeExt (basis1 1) (basis1 3))
  | 5 => addExt (addExt (wedgeExt (basis1 0) (basis1 4)) (wedgeExt (basis1 1) (basis1 4))) (wedgeExt (basis1 1) (basis1 5))
  | 6 => addExt (addExt (wedgeExt (basis1 0) (basis1 4)) (wedgeExt (basis1 0) (basis1 5))) (wedgeExt (basis1 1) (basis1 5))
  | 7 => addExt (addExt (wedgeExt (basis1 2) (basis1 4)) (wedgeExt (basis1 3) (basis1 4))) (wedgeExt (basis1 3) (basis1 5))
  | 8 => addExt (addExt (wedgeExt (basis1 2) (basis1 4)) (wedgeExt (basis1 2) (basis1 5))) (wedgeExt (basis1 3) (basis1 5))
  -- Negative block `Z^6_-` (`b = 3, 4, 5`, coordinates `6..11`): 3 diagonal + 6 off-diagonal
  | 9  => wedgeExt (basis1 6) (basis1 7)
  | 10 => wedgeExt (basis1 8) (basis1 9)
  | 11 => wedgeExt (basis1 10) (basis1 11)
  | 12 => addExt (addExt (wedgeExt (basis1 6) (basis1 8)) (wedgeExt (basis1 7) (basis1 8))) (wedgeExt (basis1 7) (basis1 9))
  | 13 => addExt (addExt (wedgeExt (basis1 6) (basis1 8)) (wedgeExt (basis1 6) (basis1 9))) (wedgeExt (basis1 7) (basis1 9))
  | 14 => addExt (addExt (wedgeExt (basis1 6) (basis1 10)) (wedgeExt (basis1 7) (basis1 10))) (wedgeExt (basis1 7) (basis1 11))
  | 15 => addExt (addExt (wedgeExt (basis1 6) (basis1 10)) (wedgeExt (basis1 6) (basis1 11))) (wedgeExt (basis1 7) (basis1 11))
  | 16 => addExt (addExt (wedgeExt (basis1 8) (basis1 10)) (wedgeExt (basis1 9) (basis1 10))) (wedgeExt (basis1 9) (basis1 11))
  | 17 => addExt (addExt (wedgeExt (basis1 8) (basis1 10)) (wedgeExt (basis1 8) (basis1 11))) (wedgeExt (basis1 9) (basis1 11))
  | _ => []

/-- Pivot Plücker 2-masks (`r = 0..17`) on which `coeffOf (nsEisensteinPivotMask s) (nsEisensteinBasis r) = δ_{r,s}`. -/
def nsEisensteinPivotMask : Nat → Nat
  | 0 => 3    | 1 => 12   | 2 => 48
  | 3 => 6    | 4 => 9    | 5 => 18   | 6 => 33   | 7 => 24   | 8 => 36
  | 9 => 192  | 10 => 768 | 11 => 3072
  | 12 => 384 | 13 => 576 | 14 => 1152 | 15 => 2112 | 16 => 1536 | 17 => 2304
  | _ => 0

def evalNSEisensteinBasis18 (coeffs : Fin 18 → Int) : ExtForm :=
  addExt (scaleExt (coeffs ⟨0, by decide⟩) (nsEisensteinBasis 0))
  (addExt (scaleExt (coeffs ⟨1, by decide⟩) (nsEisensteinBasis 1))
  (addExt (scaleExt (coeffs ⟨2, by decide⟩) (nsEisensteinBasis 2))
  (addExt (scaleExt (coeffs ⟨3, by decide⟩) (nsEisensteinBasis 3))
  (addExt (scaleExt (coeffs ⟨4, by decide⟩) (nsEisensteinBasis 4))
  (addExt (scaleExt (coeffs ⟨5, by decide⟩) (nsEisensteinBasis 5))
  (addExt (scaleExt (coeffs ⟨6, by decide⟩) (nsEisensteinBasis 6))
  (addExt (scaleExt (coeffs ⟨7, by decide⟩) (nsEisensteinBasis 7))
  (addExt (scaleExt (coeffs ⟨8, by decide⟩) (nsEisensteinBasis 8))
  (addExt (scaleExt (coeffs ⟨9, by decide⟩) (nsEisensteinBasis 9))
  (addExt (scaleExt (coeffs ⟨10, by decide⟩) (nsEisensteinBasis 10))
  (addExt (scaleExt (coeffs ⟨11, by decide⟩) (nsEisensteinBasis 11))
  (addExt (scaleExt (coeffs ⟨12, by decide⟩) (nsEisensteinBasis 12))
  (addExt (scaleExt (coeffs ⟨13, by decide⟩) (nsEisensteinBasis 13))
  (addExt (scaleExt (coeffs ⟨14, by decide⟩) (nsEisensteinBasis 14))
  (addExt (scaleExt (coeffs ⟨15, by decide⟩) (nsEisensteinBasis 15))
  (addExt (scaleExt (coeffs ⟨16, by decide⟩) (nsEisensteinBasis 16))
          (scaleExt (coeffs ⟨17, by decide⟩) (nsEisensteinBasis 17))))))))))))))))))

def projectNSEisensteinCoords (d : ExtForm) : Fin 18 → Int :=
  fun r => coeffOf (nsEisensteinPivotMask r.val) d

/-- Arbitrary `Z`-linear combination `∑ c_i (d_{1,i} ∧ (d_{2,i} ∧ d_{3,i}))` of divisor triples. -/
def evalTripleLinComb : List (Int × ExtForm × ExtForm × ExtForm) → ExtForm
  | [] => []
  | (c, d1, d2, d3) :: rest =>
    addExt (scaleExt c (wedgeExt d1 (wedgeExt d2 d3))) (evalTripleLinComb rest)

/-- Indexed `Z`-linear combination over the 18 `NS_{Q(ζ_3)}` basis generators (`r, s, t < 18`). -/
def evalNSEisensteinTripleIndexComb : List (Int × Nat × Nat × Nat) → ExtForm
  | [] => []
  | (c, r, s, t) :: rest =>
    addExt
      (scaleExt c (wedgeExt (nsEisensteinBasis r) (wedgeExt (nsEisensteinBasis s) (nsEisensteinBasis t))))
      (evalNSEisensteinTripleIndexComb rest)

/-- Split-CM `(1,1)` correspondence divisors in `NS(E_{Q(ζ_3)}^6) \ NS_{Q(ζ_3)}` (`T2^2 d + T2 d + d = 0`):
    `dSplit_j = e_{2j}∧e_{2j+6} + e_{2j}∧f_{2j+6} + f_{2j}∧e_{2j+6}`, their triple intersection `DSplit`,
    and the `T6`-fixed cyclotomic trace `DSplitAvg = DSplit + T6 DSplit + T6 (T6 DSplit)`. -/
def dSplit1 : ExtForm :=
  addExt (addExt (wedgeExt (basis1 0) (basis1 6)) (wedgeExt (basis1 0) (basis1 7))) (wedgeExt (basis1 1) (basis1 6))

def dSplit2 : ExtForm :=
  addExt (addExt (wedgeExt (basis1 2) (basis1 8)) (wedgeExt (basis1 2) (basis1 9))) (wedgeExt (basis1 3) (basis1 8))

def dSplit3 : ExtForm :=
  addExt (addExt (wedgeExt (basis1 4) (basis1 10)) (wedgeExt (basis1 4) (basis1 11))) (wedgeExt (basis1 5) (basis1 10))

def DSplit : ExtForm :=
  wedgeExt dSplit1 (wedgeExt dSplit2 dSplit3)

def DSplitAvg : ExtForm :=
  addExt (addExt DSplit (T6 DSplit)) (T6 (T6 DSplit))

-- ============================================================================
-- PART IV: Codimension-3 Eisenstein Matrix Graph Threefolds & Cycle Polarization
-- ============================================================================

/-- Eisenstein integer `(a0, a1)` representing `a0 + a1 · ω ∈ Z[ω]` (`ω^2 + ω + 1 = 0`). -/
abbrev EisensteinInt := Int × Int

/-- `3 × 3` matrix `M ∈ M_3(Z[ω])` indexing a holomorphic graph sublattice `Γ(M) ⊂ Z^6_+ ⊕ Z^6_-`. -/
abbrev EisensteinMat3 := Fin 3 → Fin 3 → EisensteinInt

/-- All 6 Eisenstein units `{1, -1, ω, -ω, ω^2 = -1 - ω, -ω^2 = 1 + ω}` (matched on `u.val` with `_` catch-all). -/
def eisensteinUnit6 (u : Fin 6) : EisensteinInt :=
  match u.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)
  | 4 => (-1, -1)
  | _ => (1, 1)

/-- Holomorphic column image `u_j(M)` of `e_j ∈ Z^6_+` under `(a0 I + a1 J_ω) ∘ τ` (`τ(e) = e`, `τ(f) = -e - f`). -/
def eisensteinColU (M : EisensteinMat3) (j : Fin 3) : ExtForm :=
  let m0 := M ⟨0, by decide⟩ j
  let m1 := M ⟨1, by decide⟩ j
  let m2 := M ⟨2, by decide⟩ j
  addExt (basis1 (2 * j.val))
    (addExt (addExt (scaleExt m0.1 (basis1 6)) (scaleExt m0.2 (basis1 7)))
      (addExt (addExt (scaleExt m1.1 (basis1 8)) (scaleExt m1.2 (basis1 9)))
              (addExt (scaleExt m2.1 (basis1 10)) (scaleExt m2.2 (basis1 11)))))

/-- Holomorphic column image `w_j(M)` of `f_j ∈ Z^6_+` under `(a0 I + a1 J_ω) ∘ τ`:
    `((a0 + a1 ω) ω^2 = (a1 - a0) - a0 ω)` so `(I + 2 J_ω)_+` intertwines with `-(I + 2 J_ω)_-`. -/
def eisensteinColW (M : EisensteinMat3) (j : Fin 3) : ExtForm :=
  let m0 := M ⟨0, by decide⟩ j
  let m1 := M ⟨1, by decide⟩ j
  let m2 := M ⟨2, by decide⟩ j
  addExt (basis1 (2 * j.val + 1))
    (addExt (addExt (scaleExt (m0.2 - m0.1) (basis1 6)) (scaleExt (-m0.1) (basis1 7)))
      (addExt (addExt (scaleExt (m1.2 - m1.1) (basis1 8)) (scaleExt (-m1.1) (basis1 9)))
              (addExt (scaleExt (m2.2 - m2.1) (basis1 10)) (scaleExt (-m2.1) (basis1 11)))))

def eisensteinCol2Form (M : EisensteinMat3) (j : Fin 3) : ExtForm :=
  wedgeExt (eisensteinColU M j) (eisensteinColW M j)

/-- Fundamental 6-form class `[Γ(M)] ∈ Λ^6(Z^12)` of the codimension-3 Eisenstein graph abelian threefold
    `Γ(M) ⊂ E_{Q(ζ_3)}^6` for ANY `3 × 3` Eisenstein matrix `M ∈ M_3(Z[ω])`. -/
def eisensteinMatrixGraphClass (M : EisensteinMat3) : ExtForm :=
  wedgeExt
    (wedgeExt (eisensteinCol2Form M ⟨0, by decide⟩) (eisensteinCol2Form M ⟨1, by decide⟩))
    (eisensteinCol2Form M ⟨2, by decide⟩)

/-- Diagonal `3 × 3` Eisenstein matrix `diag(a, b, c) ∈ M_3(Z[ω])`. -/
def diagEisensteinMat3 (a b c : EisensteinInt) : EisensteinMat3 :=
  fun r col =>
    match r.val, col.val with
    | 0, 0 => a
    | 1, 1 => b
    | 2, 2 => c
    | _, _ => (0, 0)

/-- Non-diagonal coupled `3 × 3` Eisenstein matrix witness `M_coupled ∈ M_3(Z[ω])`. -/
def M_coupled : EisensteinMat3 :=
  fun r col =>
    match r.val, col.val with
    | 0, 0 => (1, 0)   | 0, 1 => (0, 1)  | 0, 2 => (1, 1)
    | 1, 0 => (-1, -1) | 1, 1 => (1, 0)  | 1, 2 => (0, 1)
    | 2, 0 => (0, -1)  | 2, 1 => (1, -1) | 2, 2 => (1, 1)
    | _, _ => (0, 0)

/-- 2-form class `[Γ_a]` of the conjugated Eisenstein factor graph in `E_{jSrc} × E_{jDst}` (`a = a0 + a1 ω`). -/
def eisensteinFactorGraph2 (jSrc jDst : Nat) (a0 a1 : Int) : ExtForm :=
  let es := basis1 (2 * jSrc)
  let fs := basis1 (2 * jSrc + 1)
  let ed := basis1 (2 * jDst)
  let fd := basis1 (2 * jDst + 1)
  let u := addExt es (addExt (scaleExt a0 ed) (scaleExt a1 fd))
  let w := addExt fs (addExt (scaleExt (a1 - a0) ed) (scaleExt (-a0) fd))
  wedgeExt u w

/-- Diagonal Eisenstein graph threefold `[Γ(a, b, c)] = [Γ_a] ∧ [Γ_b] ∧ [Γ_c] ∈ Λ^6(Z^12)`. -/
def eisensteinDiagGraphClass (a0 a1 b0 b1 c0 c1 : Int) : ExtForm :=
  wedgeExt
    (wedgeExt (eisensteinFactorGraph2 0 3 a0 a1) (eisensteinFactorGraph2 1 4 b0 b1))
    (eisensteinFactorGraph2 2 5 c0 c1)

/-- Unconjugated ("naive") factor graph `{(z, z)}` without Eisenstein conjugation `τ` (fails Hodge `(1,1)`!). -/
def naiveUnconjugatedGraph2 : ExtForm :=
  wedgeExt (addExt (basis1 0) (basis1 6)) (addExt (basis1 1) (basis1 7))

/-- Factor-projection-cancelled graph difference `D_a = [Γ_a] - [Γ_{-a}]`. -/
def eisensteinFactorGraphDiff (jSrc jDst : Nat) (a0 a1 : Int) : ExtForm :=
  addExt (eisensteinFactorGraph2 jSrc jDst a0 a1)
    (scaleExt (-1) (eisensteinFactorGraph2 jSrc jDst (-a0) (-a1)))

/-- Signed 8-graph exterior polarization `Δ(a, b, c) = D_a ∧ D_b ∧ D_c`. -/
def eisensteinDeltaPolarization (a0 a1 b0 b1 c0 c1 : Int) : ExtForm :=
  wedgeExt
    (wedgeExt (eisensteinFactorGraphDiff 0 3 a0 a1) (eisensteinFactorGraphDiff 1 4 b0 b1))
    (eisensteinFactorGraphDiff 2 5 c0 c1)

/-- The 8 Eisenstein basis graph-polarizations `Δ(a, b, c)` for `(a, b, c) ∈ {1, ω}^3`. -/
def eisensteinDeltaBasis8 : Nat → ExtForm
  | 0 => eisensteinDeltaPolarization 1 0 1 0 1 0
  | 1 => eisensteinDeltaPolarization 1 0 1 0 0 1
  | 2 => eisensteinDeltaPolarization 1 0 0 1 1 0
  | 3 => eisensteinDeltaPolarization 1 0 0 1 0 1
  | 4 => eisensteinDeltaPolarization 0 1 1 0 1 0
  | 5 => eisensteinDeltaPolarization 0 1 1 0 0 1
  | 6 => eisensteinDeltaPolarization 0 1 0 1 1 0
  | 7 => eisensteinDeltaPolarization 0 1 0 1 0 1
  | _ => []

/-- Evaluate an arbitrary `Z`-linear combination over the 8 `Δ(a, b, c)` algebraic 6-cycle generators. -/
def evalEisensteinDeltaComb : List (Int × Nat) → ExtForm
  | [] => []
  | (c, idx) :: rest => addExt (scaleExt c (eisensteinDeltaBasis8 idx)) (evalEisensteinDeltaComb rest)

def zACoeffs : List (Int × Nat) := [(-1, 0), (1, 3), (1, 5), (1, 6), (1, 7)]
def zBCoeffs : List (Int × Nat) := [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]

/-- Signed Eisenstein graph threefold cycles realizing `8 • wA` (`40 = 5 × 8` graphs) and `8 • wB` (`48 = 6 × 8` graphs). -/
def eisensteinWeilACycle : ExtForm := evalEisensteinDeltaComb zACoeffs
def eisensteinWeilBCycle : ExtForm := evalEisensteinDeltaComb zBCoeffs

/-- `ι_+`-anti-invariant dual witnesses separating `W_{Q(ζ_3)}` from `Sym^3(NS_{Q(ζ_3)}) + L_Δ` modulo `8`
    under BOTH `cupPairing6` (`2730 = 4095 ^^^ 1365`, `2729 = 4095 ^^^ 1366`) and `gramExt` (`1365`, `1366`). -/
def dualCupWitnessA : ExtForm := [(2730, 1)]
def dualCupWitnessB : ExtForm := [(2729, 1)]
def dualGramWitnessA : ExtForm := [(1365, 1)]
def dualGramWitnessB : ExtForm := [(1366, 1)]

-- ============================================================================
-- PRIVATE ALGEBRAIC PROOF ENGINE (choice-free, zero Nat subtraction)
-- ============================================================================

private theorem four_pos : 0 < 4 := by decide

private theorem not_lt_four_of_add_four (n : Nat) (h : n + 4 < 4) : False := by
  have h1 := Nat.lt_of_succ_lt_succ h
  have h2 := Nat.lt_of_succ_lt_succ h1
  have h3 := Nat.lt_of_succ_lt_succ h2
  have h4 := Nat.lt_of_succ_lt_succ h3
  exact Nat.not_lt_zero n h4

private theorem mod_four_of_add_mul (r q : Nat) (hr : r < 4) : (r + 4 * q) % 4 = r := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem div_four_of_add_mul (r q : Nat) (hr : r < 4) : (r + 4 * q) / 4 = q := by
  rw [Nat.add_mul_div_left r q four_pos, Nat.div_eq_of_lt hr, Nat.zero_add]

private theorem eq_add_mul_four_iff (q r qUp : Nat) (hr : r < 4) :
    (q = r + 4 * qUp) ↔ (q % 4 = r ∧ q / 4 = qUp) := by
  constructor
  · intro h
    subst h
    exact ⟨mod_four_of_add_mul r qUp hr, div_four_of_add_mul r qUp hr⟩
  · rintro ⟨hm, hd⟩
    rw [← hm, ← hd, Nat.add_comm, Nat.div_add_mod]

private theorem pairOr_lt_four (a b : Nat) (ha : a < 4) (hb : b < 4) : pairOr a b < 4 := by
  match a with
  | 0 =>
    match b with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | 1 =>
    match b with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | 2 =>
    match b with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | 3 =>
    match b with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)

private theorem int_mul_four_swap (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  ac_rfl

-- ============================================================================
-- Sparse `ExtForm` Canonical Representation & `coeffOf` Algebra
-- ============================================================================

private theorem coeffOf_insertTerm (q m : Nat) (c : Int) :
    ∀ u : ExtForm, coeffOf q (insertTerm m c u) = (if q = m then c else 0) + coeffOf q u
  | [] => by
    unfold insertTerm
    split
    · next hc => subst hc; simp [coeffOf]
    · simp [coeffOf]
  | (m0, c0) :: rest => by
    unfold insertTerm
    split
    · split
      · next hc => subst hc; simp [coeffOf]
      · simp [coeffOf]
    · split
      · next hEq =>
        subst hEq
        dsimp only
        split
        · simp only [coeffOf]; split <;> omega
        · simp only [coeffOf]; split <;> omega
      · simp only [coeffOf, coeffOf_insertTerm q m c rest]
        omega

private theorem coeffOf_addExt (q : Nat) :
    ∀ (u v : ExtForm), coeffOf q (addExt u v) = coeffOf q u + coeffOf q v
  | [], _ => by simp [addExt, coeffOf]
  | (m, c) :: rest, v => by
    simp only [addExt, coeffOf, coeffOf_insertTerm, coeffOf_addExt q rest v]
    omega

private theorem coeffOf_scaleExt (q : Nat) (s : Int) :
    ∀ u : ExtForm, coeffOf q (scaleExt s u) = s * coeffOf q u
  | [] => by simp [scaleExt, coeffOf]
  | (m, c) :: rest => by
    simp only [scaleExt, coeffOf, coeffOf_insertTerm, coeffOf_scaleExt q s rest, Int.mul_add]
    split <;> simp [Int.mul_zero]

private theorem coeffOf_normalizeExt (q : Nat) :
    ∀ u : ExtForm, coeffOf q (normalizeExt u) = coeffOf q u
  | [] => rfl
  | (m, c) :: rest => by
    simp only [normalizeExt, coeffOf_insertTerm, coeffOf, coeffOf_normalizeExt q rest]

private def AllMasksGt (bound : Nat) : ExtForm → Prop
  | [] => True
  | (m, _) :: rest => bound < m ∧ AllMasksGt bound rest

private def CanonicalExt : ExtForm → Prop
  | [] => True
  | (m, c) :: rest => c ≠ 0 ∧ AllMasksGt m rest ∧ CanonicalExt rest

private theorem allMasksGt_of_lt {b1 b2 : Nat} (h : b1 < b2) :
    ∀ {u : ExtForm}, AllMasksGt b2 u → AllMasksGt b1 u
  | [], _ => trivial
  | (_, _) :: _, ⟨hHead, hTail⟩ => ⟨Nat.lt_trans h hHead, allMasksGt_of_lt h hTail⟩

private theorem allMasksGt_insertTerm {b m : Nat} (c : Int) (hbm : b < m) :
    ∀ {u : ExtForm}, AllMasksGt b u → AllMasksGt b (insertTerm m c u)
  | [], _ => by
    unfold insertTerm
    split
    · trivial
    · exact ⟨hbm, trivial⟩
  | (m0, c0) :: rest, ⟨hHead, hTail⟩ => by
    unfold insertTerm
    split
    · split
      · exact ⟨hHead, hTail⟩
      · exact ⟨hbm, hHead, hTail⟩
    · split
      · dsimp only
        split
        · exact hTail
        · exact ⟨hHead, hTail⟩
      · exact ⟨hHead, allMasksGt_insertTerm c hbm hTail⟩

private theorem canonicalExt_insertTerm (m : Nat) (c : Int) :
    ∀ {u : ExtForm}, CanonicalExt u → CanonicalExt (insertTerm m c u)
  | [], _ => by
    unfold insertTerm
    split
    · trivial
    · next hc => exact ⟨hc, trivial, trivial⟩
  | (m0, c0) :: rest, ⟨hc0, hGt, hRest⟩ => by
    unfold insertTerm
    split
    · next hLt =>
      split
      · exact ⟨hc0, hGt, hRest⟩
      · next hc => exact ⟨hc, ⟨hLt, allMasksGt_of_lt hLt hGt⟩, hc0, hGt, hRest⟩
    · next hNotLt =>
      split
      · dsimp only
        split
        · exact hRest
        · next hs => exact ⟨hs, hGt, hRest⟩
      · next hNe =>
        have hGtM : m0 < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hNotLt) (Ne.symm hNe)
        exact ⟨hc0, allMasksGt_insertTerm c hGtM hGt, canonicalExt_insertTerm m c hRest⟩

private theorem canonicalExt_addExt :
    ∀ (u : ExtForm) {v : ExtForm}, CanonicalExt v → CanonicalExt (addExt u v)
  | [], _, hv => hv
  | (m, c) :: rest, _, hv => canonicalExt_insertTerm m c (canonicalExt_addExt rest hv)

private theorem canonicalExt_scaleExt (s : Int) :
    ∀ u : ExtForm, CanonicalExt (scaleExt s u)
  | [] => trivial
  | (m, c) :: rest => canonicalExt_insertTerm m (s * c) (canonicalExt_scaleExt s rest)

private theorem canonicalExt_normalizeExt :
    ∀ u : ExtForm, CanonicalExt (normalizeExt u)
  | [] => trivial
  | (m, c) :: rest => canonicalExt_insertTerm m c (canonicalExt_normalizeExt rest)

private theorem canonicalExt_wedgeSingleTerm (m1 : Nat) (c1 : Int) :
    ∀ v : ExtForm, CanonicalExt (wedgeSingleTerm m1 c1 v)
  | [] => trivial
  | (m2, c2) :: rest =>
    canonicalExt_insertTerm (orMasks12 m1 m2) (wedgeSignMasks12 m1 m2 * c1 * c2)
      (canonicalExt_wedgeSingleTerm m1 c1 rest)

private theorem canonicalExt_wedgeExt :
    ∀ (u v : ExtForm), CanonicalExt (wedgeExt u v)
  | [], _ => trivial
  | (m1, c1) :: rest, v =>
    canonicalExt_addExt (wedgeSingleTerm m1 c1 v) (canonicalExt_wedgeExt rest v)

private theorem canonicalExt_iotaPlusExt :
    ∀ u : ExtForm, CanonicalExt (iotaPlusExt u)
  | [] => trivial
  | (m, c) :: rest =>
    canonicalExt_insertTerm m (iotaMaskSign iotaPlusFlags m * c) (canonicalExt_iotaPlusExt rest)

private theorem canonicalExt_pushJPairStep (a : Nat) :
    ∀ (upper : List (Nat × Int)) {acc : ExtForm}, CanonicalExt acc →
      CanonicalExt (pushJPairStep a upper acc)
  | [], _, hAcc => hAcc
  | (qUp, cUp) :: rest, _, hAcc => by
    unfold pushJPairStep
    have hTail := canonicalExt_pushJPairStep a rest hAcc
    dsimp only
    split
    · exact canonicalExt_insertTerm _ _ hTail
    · exact canonicalExt_insertTerm _ _ hTail
    · exact canonicalExt_insertTerm _ _ (canonicalExt_insertTerm _ _ hTail)
    · exact canonicalExt_insertTerm _ _ hTail

private theorem canonicalExt_liftJMaskPairs :
    ∀ (k m : Nat) (c : Int), CanonicalExt (liftJMaskPairs k m c)
  | 0, m, c => canonicalExt_insertTerm m c trivial
  | k + 1, m, c => canonicalExt_pushJPairStep (m % 4) (liftJMaskPairs k (m / 4) c) trivial

private theorem canonicalExt_liftJExt :
    ∀ u : ExtForm, CanonicalExt (liftJExt u)
  | [] => trivial
  | (m, c) :: rest => canonicalExt_addExt (liftJMaskPairs 6 m c) (canonicalExt_liftJExt rest)

private theorem canonicalExt_prependPairExt (a : Nat) :
    ∀ (upper : List (Nat × Int)) (acc : ExtForm), CanonicalExt acc →
      CanonicalExt (prependPairExt a upper acc)
  | [], _, hAcc => hAcc
  | (qUp, cUp) :: rest, acc, hAcc =>
    canonicalExt_insertTerm ((a % 4) + 4 * qUp) cUp (canonicalExt_prependPairExt a rest acc hAcc)

private theorem canonicalExt_icScaledDerivMask :
    ∀ (pols : List Int) (m : Nat) (c : Int), CanonicalExt (icScaledDerivMask pols m c)
  | [], _, _ => trivial
  | s :: rest, m, c => by
    unfold icScaledDerivMask
    have hUp := canonicalExt_prependPairExt (m % 4) (icScaledDerivMask rest (m / 4) c) [] trivial
    dsimp only
    split
    · exact canonicalExt_insertTerm _ _ (canonicalExt_insertTerm _ _ hUp)
    · exact canonicalExt_insertTerm _ _ (canonicalExt_insertTerm _ _ hUp)
    · exact hUp

private theorem canonicalExt_icScaledDeriv (pols : List Int) :
    ∀ u : ExtForm, CanonicalExt (icScaledDeriv pols u)
  | [] => trivial
  | (m, c) :: rest =>
    canonicalExt_addExt (icScaledDerivMask pols m c) (canonicalExt_icScaledDeriv pols rest)

private theorem coeffOf_eq_zero_of_allMasksGt {b q : Nat} (hq : q ≤ b) :
    ∀ {u : ExtForm}, AllMasksGt b u → coeffOf q u = 0
  | [], _ => rfl
  | (m0, _) :: rest, ⟨hLt, hTail⟩ => by
    have hqNe : q ≠ m0 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hq hLt)
    simp [coeffOf, hqNe, coeffOf_eq_zero_of_allMasksGt hq hTail]

private theorem canonicalExt_ext :
    ∀ {u v : ExtForm}, CanonicalExt u → CanonicalExt v →
      (∀ q : Nat, coeffOf q u = coeffOf q v) → u = v
  | [], [], _, _, _ => rfl
  | [], (m2, c2) :: r2, _, ⟨hc2, hGt2, _⟩, h => by
    have hm2 := h m2
    simp only [coeffOf, ite_true, coeffOf_eq_zero_of_allMasksGt (Nat.le_refl m2) hGt2,
      Int.add_zero] at hm2
    exact False.elim (hc2 hm2.symm)
  | (m1, c1) :: r1, [], ⟨hc1, hGt1, _⟩, _, h => by
    have hm1 := h m1
    simp only [coeffOf, ite_true, coeffOf_eq_zero_of_allMasksGt (Nat.le_refl m1) hGt1,
      Int.add_zero] at hm1
    exact False.elim (hc1 hm1)
  | (m1, c1) :: r1, (m2, c2) :: r2, ⟨hc1, hGt1, hCan1⟩, ⟨hc2, hGt2, hCan2⟩, h => by
    if hLt12 : m1 < m2 then
      have hm1 := h m1
      have hNe12 : m1 ≠ m2 := Nat.ne_of_lt hLt12
      have hZero2 : coeffOf m1 r2 = 0 :=
        coeffOf_eq_zero_of_allMasksGt (Nat.le_of_lt hLt12) hGt2
      have hZero1 : coeffOf m1 r1 = 0 :=
        coeffOf_eq_zero_of_allMasksGt (Nat.le_refl m1) hGt1
      simp only [coeffOf, ite_true, hNe12, ite_false, hZero1, hZero2, Int.add_zero] at hm1
      exact False.elim (hc1 hm1)
    else if hEq12 : m1 = m2 then
      subst hEq12
      have hm1 := h m1
      have hZero1 : coeffOf m1 r1 = 0 :=
        coeffOf_eq_zero_of_allMasksGt (Nat.le_refl m1) hGt1
      have hZero2 : coeffOf m1 r2 = 0 :=
        coeffOf_eq_zero_of_allMasksGt (Nat.le_refl m1) hGt2
      simp only [coeffOf, ite_true, hZero1, hZero2, Int.add_zero] at hm1
      subst hm1
      have hTailEq : r1 = r2 := canonicalExt_ext hCan1 hCan2 (fun q => by
        if hqm : q = m1 then
          subst hqm
          rw [hZero1, hZero2]
        else
          have hq := h q
          simp only [coeffOf, hqm, ite_false, Int.zero_add] at hq
          exact hq)
      rw [hTailEq]
    else
      have hLt21 : m2 < m1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt12) (Ne.symm hEq12)
      have hm2 := h m2
      have hNe21 : m2 ≠ m1 := Nat.ne_of_lt hLt21
      have hZero1 : coeffOf m2 r1 = 0 :=
        coeffOf_eq_zero_of_allMasksGt (Nat.le_of_lt hLt21) hGt1
      have hZero2 : coeffOf m2 r2 = 0 :=
        coeffOf_eq_zero_of_allMasksGt (Nat.le_refl m2) hGt2
      simp only [coeffOf, ite_true, hNe21, ite_false, hZero1, hZero2, Int.add_zero] at hm2
      exact False.elim (hc2 hm2.symm)

-- ============================================================================
-- Parameterized `k`-Pair Exterior Wedge & Gram Algebra (`k = 6` -> `Z^12`)
-- ============================================================================

private def wedgeSingleTermK (k m1 : Nat) (c1 : Int) : ExtForm → ExtForm
  | [] => []
  | (m2, c2) :: rest =>
    insertTerm (orPairs k m1 m2) (wedgeSignPairs k m1 m2 * c1 * c2)
      (wedgeSingleTermK k m1 c1 rest)

private def wedgeExtK (k : Nat) : ExtForm → ExtForm → ExtForm
  | [], _ => []
  | (m1, c1) :: rest, b => addExt (wedgeSingleTermK k m1 c1 b) (wedgeExtK k rest b)

private theorem wedgeSingleTermK_six (m1 : Nat) (c1 : Int) :
    ∀ v : ExtForm, wedgeSingleTermK 6 m1 c1 v = wedgeSingleTerm m1 c1 v
  | [] => rfl
  | (_, _) :: rest => by
    simp only [wedgeSingleTermK, wedgeSingleTerm, orMasks12, wedgeSignMasks12,
      wedgeSingleTermK_six m1 c1 rest]

private theorem wedgeExtK_six :
    ∀ (u v : ExtForm), wedgeExtK 6 u v = wedgeExt u v
  | [], _ => rfl
  | (m1, c1) :: rest, v => by
    simp only [wedgeExtK, wedgeExt, wedgeSingleTermK_six, wedgeExtK_six rest v]

private theorem coeffOf_wedgeSingleTermK_add (k q m1 : Nat) (c1 c0 : Int) :
    ∀ v : ExtForm,
      coeffOf q (wedgeSingleTermK k m1 (c1 + c0) v) =
        coeffOf q (wedgeSingleTermK k m1 c1 v) + coeffOf q (wedgeSingleTermK k m1 c0 v)
  | [] => by simp [wedgeSingleTermK, coeffOf]
  | (m2, c2) :: rest => by
    simp only [wedgeSingleTermK, coeffOf_insertTerm,
      coeffOf_wedgeSingleTermK_add k q m1 c1 c0 rest]
    split
    · have hDist : wedgeSignPairs k m1 m2 * (c1 + c0) * c2 =
          wedgeSignPairs k m1 m2 * c1 * c2 + wedgeSignPairs k m1 m2 * c0 * c2 := by
        rw [Int.mul_add, Int.add_mul]
      rw [hDist]
      omega
    · omega

private theorem coeffOf_wedgeSingleTermK_zero (k q m1 : Nat) :
    ∀ v : ExtForm, coeffOf q (wedgeSingleTermK k m1 0 v) = 0
  | [] => rfl
  | (_, _) :: rest => by
    simp only [wedgeSingleTermK, Int.mul_zero, Int.zero_mul, coeffOf_insertTerm,
      coeffOf_wedgeSingleTermK_zero k q m1 rest]
    split <;> rfl

private theorem coeffOf_wedgeSingleTermK_insert_right (k q m1 : Nat) (c1 : Int) (m2 : Nat) (c2 : Int) :
    ∀ v : ExtForm,
      coeffOf q (wedgeSingleTermK k m1 c1 (insertTerm m2 c2 v)) =
        (if q = orPairs k m1 m2 then wedgeSignPairs k m1 m2 * c1 * c2 else 0) +
          coeffOf q (wedgeSingleTermK k m1 c1 v)
  | [] => by
    unfold insertTerm
    split
    · next hc2 => subst hc2; simp [wedgeSingleTermK, coeffOf, Int.mul_zero]
    · simp [wedgeSingleTermK, coeffOf_insertTerm, coeffOf]
  | (m0, c0) :: rest => by
    unfold insertTerm
    split
    · split
      · next hc2 => subst hc2; simp [Int.mul_zero]
      · simp [wedgeSingleTermK, coeffOf_insertTerm]
    · split
      · next hEq =>
        subst hEq
        dsimp only
        split
        · next hs =>
          simp only [wedgeSingleTermK, coeffOf_insertTerm]
          split
          · have hZero : wedgeSignPairs k m1 m2 * c1 * c2 +
                wedgeSignPairs k m1 m2 * c1 * c0 = 0 := by
              rw [← Int.mul_add, hs, Int.mul_zero]
            omega
          · omega
        · simp only [wedgeSingleTermK, coeffOf_insertTerm]
          split
          · rw [Int.mul_add]; omega
          · omega
      · simp only [wedgeSingleTermK, coeffOf_insertTerm,
          coeffOf_wedgeSingleTermK_insert_right k q m1 c1 m2 c2 rest]
        omega

private theorem coeffOf_wedgeExtK_insert_left (k q m1 : Nat) (c1 : Int) :
    ∀ (u v : ExtForm),
      coeffOf q (wedgeExtK k (insertTerm m1 c1 u) v) =
        coeffOf q (wedgeSingleTermK k m1 c1 v) + coeffOf q (wedgeExtK k u v)
  | [], v => by
    unfold insertTerm
    split
    · next hc1 => subst hc1; simp [wedgeExtK, coeffOf, coeffOf_wedgeSingleTermK_zero]
    · simp [wedgeExtK, coeffOf_addExt, coeffOf]
  | (m0, c0) :: rest, v => by
    unfold insertTerm
    split
    · split
      · next hc1 => subst hc1; simp [coeffOf_wedgeSingleTermK_zero]
      · simp [wedgeExtK, coeffOf_addExt]
    · split
      · next hEq =>
        subst hEq
        dsimp only
        split
        · next hs =>
          simp only [wedgeExtK, coeffOf_addExt]
          have hSum : coeffOf q (wedgeSingleTermK k m1 c1 v) +
              coeffOf q (wedgeSingleTermK k m1 c0 v) = 0 := by
            rw [← coeffOf_wedgeSingleTermK_add, hs, coeffOf_wedgeSingleTermK_zero]
          omega
        · simp only [wedgeExtK, coeffOf_addExt, coeffOf_wedgeSingleTermK_add]
          omega
      · simp only [wedgeExtK, coeffOf_addExt, coeffOf_wedgeExtK_insert_left k q m1 c1 rest v]
        omega

private theorem coeffOf_wedgeExtK_add_left (k q : Nat) :
    ∀ (u1 u2 v : ExtForm),
      coeffOf q (wedgeExtK k (addExt u1 u2) v) =
        coeffOf q (wedgeExtK k u1 v) + coeffOf q (wedgeExtK k u2 v)
  | [], _, _ => by simp [addExt, wedgeExtK, coeffOf]
  | (m1, c1) :: rest, u2, v => by
    simp only [addExt, coeffOf_wedgeExtK_insert_left, wedgeExtK, coeffOf_addExt,
      coeffOf_wedgeExtK_add_left k q rest u2 v]
    omega

private theorem coeffOf_wedgeSingleTermK_add_right (k q m1 : Nat) (c1 : Int) :
    ∀ (v1 v2 : ExtForm),
      coeffOf q (wedgeSingleTermK k m1 c1 (addExt v1 v2)) =
        coeffOf q (wedgeSingleTermK k m1 c1 v1) + coeffOf q (wedgeSingleTermK k m1 c1 v2)
  | [], _ => by simp [addExt, wedgeSingleTermK, coeffOf]
  | (m2, c2) :: rest, v2 => by
    simp only [addExt, coeffOf_wedgeSingleTermK_insert_right, wedgeSingleTermK, coeffOf_insertTerm,
      coeffOf_wedgeSingleTermK_add_right k q m1 c1 rest v2]
    omega

private theorem coeffOf_wedgeExtK_add_right (k q : Nat) :
    ∀ (u v1 v2 : ExtForm),
      coeffOf q (wedgeExtK k u (addExt v1 v2)) =
        coeffOf q (wedgeExtK k u v1) + coeffOf q (wedgeExtK k u v2)
  | [], _, _ => by simp [wedgeExtK, coeffOf]
  | (m1, c1) :: rest, v1, v2 => by
    simp only [wedgeExtK, coeffOf_addExt, coeffOf_wedgeSingleTermK_add_right,
      coeffOf_wedgeExtK_add_right k q rest v1 v2]
    omega

private theorem coeffOf_wedgeSingleTermK_scale_left (k q m1 : Nat) (s c1 : Int) :
    ∀ v : ExtForm,
      coeffOf q (wedgeSingleTermK k m1 (s * c1) v) =
        s * coeffOf q (wedgeSingleTermK k m1 c1 v)
  | [] => by simp [wedgeSingleTermK, coeffOf]
  | (m2, c2) :: rest => by
    simp only [wedgeSingleTermK, coeffOf_insertTerm,
      coeffOf_wedgeSingleTermK_scale_left k q m1 s c1 rest, Int.mul_add]
    split
    · have hAlg : wedgeSignPairs k m1 m2 * (s * c1) * c2 =
          s * (wedgeSignPairs k m1 m2 * c1 * c2) := by ac_rfl
      rw [hAlg]
    · simp [Int.mul_zero]

private theorem coeffOf_wedgeExtK_scale_left (k q : Nat) (s : Int) :
    ∀ (u v : ExtForm),
      coeffOf q (wedgeExtK k (scaleExt s u) v) = s * coeffOf q (wedgeExtK k u v)
  | [], _ => by simp [scaleExt, wedgeExtK, coeffOf]
  | (m1, c1) :: rest, v => by
    simp only [scaleExt, coeffOf_wedgeExtK_insert_left, wedgeExtK, coeffOf_addExt,
      coeffOf_wedgeSingleTermK_scale_left, coeffOf_wedgeExtK_scale_left k q s rest v, Int.mul_add]

private theorem coeffOf_wedgeSingleTermK_scale_right (k q m1 : Nat) (c1 s : Int) :
    ∀ v : ExtForm,
      coeffOf q (wedgeSingleTermK k m1 c1 (scaleExt s v)) =
        s * coeffOf q (wedgeSingleTermK k m1 c1 v)
  | [] => by simp [scaleExt, wedgeSingleTermK, coeffOf]
  | (m2, c2) :: rest => by
    simp only [scaleExt, coeffOf_wedgeSingleTermK_insert_right, wedgeSingleTermK, coeffOf_insertTerm,
      coeffOf_wedgeSingleTermK_scale_right k q m1 c1 s rest, Int.mul_add]
    split
    · have hAlg : wedgeSignPairs k m1 m2 * c1 * (s * c2) =
          s * (wedgeSignPairs k m1 m2 * c1 * c2) := by ac_rfl
      rw [hAlg]
    · simp [Int.mul_zero]

private theorem coeffOf_wedgeExtK_scale_right (k q : Nat) (s : Int) :
    ∀ (u v : ExtForm),
      coeffOf q (wedgeExtK k u (scaleExt s v)) = s * coeffOf q (wedgeExtK k u v)
  | [], _ => by simp [wedgeExtK, coeffOf]
  | (m1, c1) :: rest, v => by
    simp only [wedgeExtK, coeffOf_addExt, coeffOf_wedgeSingleTermK_scale_right,
      coeffOf_wedgeExtK_scale_right k q s rest v, Int.mul_add]

private theorem cupPairing6_add_left (u1 u2 v : ExtForm) :
    cupPairing6 (addExt u1 u2) v = cupPairing6 u1 v + cupPairing6 u2 v := by
  unfold cupPairing6
  rw [← wedgeExtK_six, ← wedgeExtK_six u1 v, ← wedgeExtK_six u2 v]
  exact coeffOf_wedgeExtK_add_left 6 4095 u1 u2 v

private theorem cupPairing6_scale_left (s : Int) (u v : ExtForm) :
    cupPairing6 (scaleExt s u) v = s * cupPairing6 u v := by
  unfold cupPairing6
  rw [← wedgeExtK_six, ← wedgeExtK_six u v]
  exact coeffOf_wedgeExtK_scale_left 6 4095 s u v

private theorem cupPairing6_scale_right (s : Int) (u v : ExtForm) :
    cupPairing6 u (scaleExt s v) = s * cupPairing6 u v := by
  unfold cupPairing6
  rw [← wedgeExtK_six, ← wedgeExtK_six u v]
  exact coeffOf_wedgeExtK_scale_right 6 4095 s u v

-- ============================================================================
-- Parameterized `k`-Pair Eisenstein Hermitian Gram Inner Product `gramExtK`
-- ============================================================================

private def gramSingleMaskK (k m1 : Nat) : ExtForm → Int
  | [] => 0
  | (m2, c2) :: rest => gramMasksPairs k m1 m2 * c2 + gramSingleMaskK k m1 rest

private def gramExtK (k : Nat) : ExtForm → ExtForm → Int
  | [], _ => 0
  | (m1, c1) :: rest, b => c1 * gramSingleMaskK k m1 b + gramExtK k rest b

private theorem gramSingleMaskK_six (m1 : Nat) :
    ∀ v : ExtForm, gramSingleMaskK 6 m1 v = gramSingleMask m1 v
  | [] => rfl
  | (_, _) :: rest => by
    simp only [gramSingleMaskK, gramSingleMask, gramMasks12, gramSingleMaskK_six m1 rest]

private theorem gramExtK_six :
    ∀ (u v : ExtForm), gramExtK 6 u v = gramExt u v
  | [], _ => rfl
  | (m1, _) :: rest, v => by
    simp only [gramExtK, gramExt, gramSingleMaskK_six m1 v, gramExtK_six rest v]

private theorem gramPair2_comm (a b : Nat) : gramPair2 a b = gramPair2 b a := by
  have ha : a % 4 < 4 := Nat.mod_lt a four_pos
  have hb : b % 4 < 4 := Nat.mod_lt b four_pos
  unfold gramPair2
  revert ha hb
  generalize a % 4 = ra
  generalize b % 4 = rb
  intro ha hb
  match ra with
  | 0 => match rb with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | 1 => match rb with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | 2 => match rb with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | 3 => match rb with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
  | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)

private theorem gramMasksPairs_comm :
    ∀ (k m1 m2 : Nat), gramMasksPairs k m1 m2 = gramMasksPairs k m2 m1
  | 0, m1, m2 => by
    unfold gramMasksPairs
    split
    · next h => subst h; simp
    · next h =>
      have h' : ¬ (m2 = m1) := fun hEq => h hEq.symm
      simp [h']
  | k + 1, m1, m2 => by
    simp only [gramMasksPairs, gramPair2_comm (m1 % 4) (m2 % 4),
      gramMasksPairs_comm k (m1 / 4) (m2 / 4)]

private theorem gramSingleMaskK_insertTerm (k m1 m2 : Nat) (c2 : Int) :
    ∀ v : ExtForm,
      gramSingleMaskK k m1 (insertTerm m2 c2 v) =
        gramMasksPairs k m1 m2 * c2 + gramSingleMaskK k m1 v
  | [] => by
    unfold insertTerm
    split
    · next hc => subst hc; simp [gramSingleMaskK]
    · simp [gramSingleMaskK]
  | (m0, c0) :: rest => by
    unfold insertTerm
    split
    · split
      · next hc => subst hc; simp [gramSingleMaskK]
      · simp [gramSingleMaskK]
    · split
      · next hEq =>
        subst hEq
        dsimp only
        split
        · next hs =>
          simp only [gramSingleMaskK]
          have hZero : gramMasksPairs k m1 m2 * (c2 + c0) = 0 := by rw [hs, Int.mul_zero]
          rw [Int.mul_add] at hZero
          omega
        · simp only [gramSingleMaskK, Int.mul_add]
          omega
      · simp only [gramSingleMaskK, gramSingleMaskK_insertTerm k m1 m2 c2 rest]
        omega

private theorem gramSingleMaskK_addExt (k m1 : Nat) :
    ∀ (u v : ExtForm), gramSingleMaskK k m1 (addExt u v) =
      gramSingleMaskK k m1 u + gramSingleMaskK k m1 v
  | [], _ => by simp [addExt, gramSingleMaskK]
  | (m2, c2) :: rest, v => by
    simp only [addExt, gramSingleMaskK, gramSingleMaskK_insertTerm,
      gramSingleMaskK_addExt k m1 rest v]
    omega

private theorem gramSingleMaskK_scaleExt (k m1 : Nat) (s : Int) :
    ∀ v : ExtForm, gramSingleMaskK k m1 (scaleExt s v) = s * gramSingleMaskK k m1 v
  | [] => by simp [scaleExt, gramSingleMaskK]
  | (m2, c2) :: rest => by
    simp only [scaleExt, gramSingleMaskK, gramSingleMaskK_insertTerm,
      gramSingleMaskK_scaleExt k m1 s rest, Int.mul_add]
    have hAlg : gramMasksPairs k m1 m2 * (s * c2) = s * (gramMasksPairs k m1 m2 * c2) := by ac_rfl
    rw [hAlg]

private theorem gramExtK_insertTerm_left (k m1 : Nat) (c1 : Int) :
    ∀ (u v : ExtForm),
      gramExtK k (insertTerm m1 c1 u) v = c1 * gramSingleMaskK k m1 v + gramExtK k u v
  | [], _ => by
    unfold insertTerm
    split
    · next hc => subst hc; simp [gramExtK]
    · simp [gramExtK]
  | (m0, c0) :: rest, v => by
    unfold insertTerm
    split
    · split
      · next hc => subst hc; simp [gramExtK]
      · simp [gramExtK]
    · split
      · next hEq =>
        subst hEq
        dsimp only
        split
        · next hs =>
          simp only [gramExtK]
          have hZero : (c1 + c0) * gramSingleMaskK k m1 v = 0 := by rw [hs, Int.zero_mul]
          rw [Int.add_mul] at hZero
          omega
        · simp only [gramExtK, Int.add_mul]
          omega
      · simp only [gramExtK, gramExtK_insertTerm_left k m1 c1 rest v]
        omega

private theorem gramExtK_add_left (k : Nat) :
    ∀ (u1 u2 v : ExtForm), gramExtK k (addExt u1 u2) v = gramExtK k u1 v + gramExtK k u2 v
  | [], _, _ => by simp [addExt, gramExtK]
  | (m1, c1) :: rest, u2, v => by
    simp only [addExt, gramExtK, gramExtK_insertTerm_left, gramExtK_add_left k rest u2 v]
    omega

private theorem gramExtK_add_right (k : Nat) :
    ∀ (u v1 v2 : ExtForm), gramExtK k u (addExt v1 v2) = gramExtK k u v1 + gramExtK k u v2
  | [], _, _ => by simp [gramExtK]
  | (m1, c1) :: rest, v1, v2 => by
    simp only [gramExtK, gramSingleMaskK_addExt, Int.mul_add, gramExtK_add_right k rest v1 v2]
    omega

private theorem gramExtK_scale_left (k : Nat) (s : Int) :
    ∀ (u v : ExtForm), gramExtK k (scaleExt s u) v = s * gramExtK k u v
  | [], _ => by simp [scaleExt, gramExtK]
  | (m1, c1) :: rest, v => by
    simp only [scaleExt, gramExtK, gramExtK_insertTerm_left,
      gramExtK_scale_left k s rest v, Int.mul_add, Int.mul_assoc]

private theorem gramExtK_scale_right (k : Nat) (s : Int) :
    ∀ (u v : ExtForm), gramExtK k u (scaleExt s v) = s * gramExtK k u v
  | [], _ => by simp [gramExtK]
  | (m1, c1) :: rest, v => by
    simp only [gramExtK, gramSingleMaskK_scaleExt, gramExtK_scale_right k s rest v, Int.mul_add]
    have hAlg : c1 * (s * gramSingleMaskK k m1 v) = s * (c1 * gramSingleMaskK k m1 v) := by ac_rfl
    rw [hAlg]

private theorem gramExtK_single_comm (k m1 : Nat) :
    ∀ v : ExtForm, gramSingleMaskK k m1 v = gramExtK k v [(m1, 1)]
  | [] => rfl
  | (m2, c2) :: rest => by
    simp only [gramSingleMaskK, gramExtK, Int.mul_one, Int.add_zero,
      gramMasksPairs_comm k m1 m2, Int.mul_comm (gramMasksPairs k m2 m1) c2,
      gramExtK_single_comm k m1 rest]

private theorem gramExtK_nil_right (k : Nat) :
    ∀ u : ExtForm, gramExtK k u [] = 0
  | [] => rfl
  | (_, _) :: r1 => by
    simp only [gramExtK, gramSingleMaskK, Int.mul_zero, Int.zero_add, gramExtK_nil_right k r1]

private theorem gramExtK_comm (k : Nat) :
    ∀ (u v : ExtForm), gramExtK k u v = gramExtK k v u
  | [], v => (gramExtK_nil_right k v).symm
  | (m1, c1) :: r1, v => by
    have hSplit : gramExtK k v ((m1, c1) :: r1) =
        c1 * gramSingleMaskK k m1 v + gramExtK k v r1 := by
      rw [gramExtK_single_comm k m1 v]
      induction v with
      | nil => simp [gramExtK]
      | cons hd rv ih =>
        rcases hd with ⟨m2, c2⟩
        simp only [gramExtK, gramSingleMaskK, Int.add_zero, Int.mul_one, Int.mul_add, ih]
        have hAlg : c2 * (gramMasksPairs k m2 m1 * c1) = c1 * (c2 * gramMasksPairs k m2 m1) := by ac_rfl
        rw [hAlg]
        omega
    rw [hSplit, ← gramExtK_comm k r1 v]
    rfl

private theorem gramSingleMask_insertTerm (m1 m2 : Nat) (c2 : Int) (v : ExtForm) :
    gramSingleMask m1 (insertTerm m2 c2 v) = gramMasks12 m1 m2 * c2 + gramSingleMask m1 v := by
  rw [← gramSingleMaskK_six, gramSingleMaskK_insertTerm, gramSingleMaskK_six]
  rfl

private theorem gramExt_insertTerm_left (m1 : Nat) (c1 : Int) (u v : ExtForm) :
    gramExt (insertTerm m1 c1 u) v = c1 * gramSingleMask m1 v + gramExt u v := by
  rw [← gramExtK_six, gramExtK_insertTerm_left, gramSingleMaskK_six, gramExtK_six]

private theorem coeffOf_wedgeSingleTerm_insert_right (q m1 : Nat) (c1 : Int) (m2 : Nat) (c2 : Int)
    (v : ExtForm) :
    coeffOf q (wedgeSingleTerm m1 c1 (insertTerm m2 c2 v)) =
      (if q = orMasks12 m1 m2 then wedgeSignMasks12 m1 m2 * c1 * c2 else 0) +
        coeffOf q (wedgeSingleTerm m1 c1 v) := by
  rw [← wedgeSingleTermK_six, coeffOf_wedgeSingleTermK_insert_right, wedgeSingleTermK_six]
  rfl

private theorem coeffOf_wedgeExt_insert_left (q m1 : Nat) (c1 : Int) (u v : ExtForm) :
    coeffOf q (wedgeExt (insertTerm m1 c1 u) v) =
      coeffOf q (wedgeSingleTerm m1 c1 v) + coeffOf q (wedgeExt u v) := by
  rw [← wedgeExtK_six, coeffOf_wedgeExtK_insert_left, wedgeSingleTermK_six, wedgeExtK_six]

private theorem gramExt_comm (u v : ExtForm) : gramExt u v = gramExt v u := by
  rw [← gramExtK_six, ← gramExtK_six v u]
  exact gramExtK_comm 6 u v

private theorem gramExt_add_left (u1 u2 v : ExtForm) :
    gramExt (addExt u1 u2) v = gramExt u1 v + gramExt u2 v := by
  rw [← gramExtK_six, ← gramExtK_six u1 v, ← gramExtK_six u2 v]
  exact gramExtK_add_left 6 u1 u2 v

private theorem gramExt_scale_left (s : Int) (u v : ExtForm) :
    gramExt (scaleExt s u) v = s * gramExt u v := by
  rw [← gramExtK_six, ← gramExtK_six u v]
  exact gramExtK_scale_left 6 s u v

private theorem gramExt_scale_right (s : Int) (u v : ExtForm) :
    gramExt u (scaleExt s v) = s * gramExt u v := by
  rw [← gramExtK_six, ← gramExtK_six u v]
  exact gramExtK_scale_right 6 s u v

-- ============================================================================
-- Factor-Parity Automorphism `iotaPlusExt` Isometry & Wedge Multiplicativity
-- ============================================================================

private theorem coeffOf_iotaPlusExt (q : Nat) :
    ∀ u : ExtForm, coeffOf q (iotaPlusExt u) = iotaMaskSign iotaPlusFlags q * coeffOf q u
  | [] => by simp [iotaPlusExt, coeffOf]
  | (m0, c0) :: rest => by
    simp only [iotaPlusExt, coeffOf_insertTerm, coeffOf,
      coeffOf_iotaPlusExt q rest, Int.mul_add]
    split
    · next hEq => subst hEq; simp
    · simp [Int.mul_zero]

private theorem iotaPairSign_gramPair2 (negB : Bool) (a b : Nat) :
    iotaPairSign negB a * iotaPairSign negB b * gramPair2 a b = gramPair2 a b := by
  have ha : a % 4 < 4 := Nat.mod_lt a four_pos
  have hb : b % 4 < 4 := Nat.mod_lt b four_pos
  unfold iotaPairSign gramPair2
  revert ha hb
  generalize a % 4 = ra
  generalize b % 4 = rb
  intro ha hb
  cases negB
  · match ra with
    | 0 | 1 | 2 | 3 =>
      match rb with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)
  · match ra with
    | 0 => match rb with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | 1 => match rb with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | 2 => match rb with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | 3 => match rb with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)

private theorem iotaMaskSign_gramMasksPairs :
    ∀ (flags : List Bool) (m1 m2 : Nat),
      iotaMaskSign flags m1 * iotaMaskSign flags m2 * gramMasksPairs flags.length m1 m2 =
        gramMasksPairs flags.length m1 m2
  | [], m1, m2 => by simp [iotaMaskSign]
  | negB :: rest, m1, m2 => by
    simp only [List.length, iotaMaskSign, gramMasksPairs]
    have hRearr :
        (iotaPairSign negB (m1 % 4) * iotaMaskSign rest (m1 / 4)) *
          (iotaPairSign negB (m2 % 4) * iotaMaskSign rest (m2 / 4)) *
          (gramPair2 (m1 % 4) (m2 % 4) * gramMasksPairs rest.length (m1 / 4) (m2 / 4)) =
        (iotaPairSign negB (m1 % 4) * iotaPairSign negB (m2 % 4) * gramPair2 (m1 % 4) (m2 % 4)) *
          (iotaMaskSign rest (m1 / 4) * iotaMaskSign rest (m2 / 4) *
            gramMasksPairs rest.length (m1 / 4) (m2 / 4)) := by
      ac_rfl
    rw [hRearr, iotaPairSign_gramPair2, iotaMaskSign_gramMasksPairs rest (m1 / 4) (m2 / 4)]

private theorem gramSingleMask_iotaPlusExt (m1 : Nat) :
    ∀ v : ExtForm,
      iotaMaskSign iotaPlusFlags m1 * gramSingleMask m1 (iotaPlusExt v) =
        gramSingleMask m1 v
  | [] => by simp [iotaPlusExt, gramSingleMask]
  | (m2, c2) :: rest => by
    have hLen : iotaPlusFlags.length = 6 := rfl
    simp only [iotaPlusExt, gramSingleMask_insertTerm, Int.mul_add,
      gramSingleMask_iotaPlusExt m1 rest, gramSingleMask]
    have hTerm : iotaMaskSign iotaPlusFlags m1 *
        (gramMasks12 m1 m2 * (iotaMaskSign iotaPlusFlags m2 * c2)) =
        (iotaMaskSign iotaPlusFlags m1 * iotaMaskSign iotaPlusFlags m2 *
          gramMasksPairs iotaPlusFlags.length m1 m2) * c2 := by
      rw [hLen]; unfold gramMasks12; ac_rfl
    rw [hTerm, iotaMaskSign_gramMasksPairs, hLen]
    rfl

private theorem gramExt_iotaPlusExt :
    ∀ (u v : ExtForm), gramExt (iotaPlusExt u) (iotaPlusExt v) = gramExt u v
  | [], _ => rfl
  | (m1, c1) :: rest, v => by
    simp only [iotaPlusExt, gramExt_insertTerm_left, gramExt_iotaPlusExt rest v, gramExt]
    have hHead : (iotaMaskSign iotaPlusFlags m1 * c1) * gramSingleMask m1 (iotaPlusExt v) =
        c1 * (iotaMaskSign iotaPlusFlags m1 * gramSingleMask m1 (iotaPlusExt v)) := by
      ac_rfl
    rw [hHead, gramSingleMask_iotaPlusExt]

private theorem iotaPairSign_pairWedgeSign (negB : Bool) (a b : Nat) (ha : a < 4) (hb : b < 4) :
    pairWedgeSign a b * iotaPairSign negB a * iotaPairSign negB b =
      iotaPairSign negB (pairOr a b) * pairWedgeSign a b := by
  cases negB
  · match a with
    | 0 | 1 | 2 | 3 =>
      match b with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)
  · match a with
    | 0 => match b with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | 1 => match b with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | 2 => match b with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | 3 => match b with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m hb)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)

private theorem iotaMaskSign_wedgeSignPairs :
    ∀ (flags : List Bool) (m1 m2 : Nat),
      wedgeSignPairs flags.length m1 m2 * iotaMaskSign flags m1 * iotaMaskSign flags m2 =
        iotaMaskSign flags (orPairs flags.length m1 m2) * wedgeSignPairs flags.length m1 m2
  | [], _, _ => by simp [iotaMaskSign]
  | negB :: rest, m1, m2 => by
    have ha : m1 % 4 < 4 := Nat.mod_lt m1 four_pos
    have hb : m2 % 4 < 4 := Nat.mod_lt m2 four_pos
    have hor : pairOr (m1 % 4) (m2 % 4) < 4 := pairOr_lt_four (m1 % 4) (m2 % 4) ha hb
    simp only [List.length, iotaMaskSign, orPairs, wedgeSignPairs,
      mod_four_of_add_mul (pairOr (m1 % 4) (m2 % 4)) (orPairs rest.length (m1 / 4) (m2 / 4)) hor,
      div_four_of_add_mul (pairOr (m1 % 4) (m2 % 4)) (orPairs rest.length (m1 / 4) (m2 / 4)) hor]
    let pw := pairWedgeSign (m1 % 4) (m2 % 4)
    let cr := if (popcountPairs rest.length (m1 / 4) * pairPop (m2 % 4)) % 2 == 1 then (-1 : Int) else 1
    let ws := wedgeSignPairs rest.length (m1 / 4) (m2 / 4)
    let s1a := iotaPairSign negB (m1 % 4)
    let s1q := iotaMaskSign rest (m1 / 4)
    let s2b := iotaPairSign negB (m2 % 4)
    let s2q := iotaMaskSign rest (m2 / 4)
    have hRearr : pw * cr * ws * (s1a * s1q) * (s2b * s2q) =
        (pw * s1a * s2b) * cr * (ws * s1q * s2q) := by
      ac_rfl
    change pw * cr * ws * (s1a * s1q) * (s2b * s2q) = _
    rw [hRearr]
    unfold pw s1a s2b ws s1q s2q
    rw [iotaPairSign_pairWedgeSign negB (m1 % 4) (m2 % 4) ha hb,
      iotaMaskSign_wedgeSignPairs rest (m1 / 4) (m2 / 4)]
    unfold cr
    ac_rfl

private theorem coeffOf_wedgeSingleTerm_iotaPlusExt (q m1 : Nat) (c1 : Int) :
    ∀ v : ExtForm,
      coeffOf q (wedgeSingleTerm m1 (iotaMaskSign iotaPlusFlags m1 * c1) (iotaPlusExt v)) =
        iotaMaskSign iotaPlusFlags q * coeffOf q (wedgeSingleTerm m1 c1 v)
  | [] => by simp [iotaPlusExt, wedgeSingleTerm, coeffOf]
  | (m2, c2) :: rest => by
    have hLen : iotaPlusFlags.length = 6 := rfl
    simp only [iotaPlusExt, coeffOf_wedgeSingleTerm_insert_right,
      coeffOf_wedgeSingleTerm_iotaPlusExt q m1 c1 rest,
      wedgeSingleTerm, coeffOf_insertTerm, Int.mul_add]
    unfold orMasks12 wedgeSignMasks12
    split
    · next hEq =>
      subst hEq
      have hSgn := iotaMaskSign_wedgeSignPairs iotaPlusFlags m1 m2
      rw [hLen] at hSgn
      have hAlg : wedgeSignPairs 6 m1 m2 * (iotaMaskSign iotaPlusFlags m1 * c1) *
          (iotaMaskSign iotaPlusFlags m2 * c2) =
          (wedgeSignPairs 6 m1 m2 * iotaMaskSign iotaPlusFlags m1 *
            iotaMaskSign iotaPlusFlags m2) * (c1 * c2) := by
        ac_rfl
      rw [hAlg, hSgn]
      ac_rfl
    · simp [Int.mul_zero]

private theorem iotaPlusExt_wedgeExt (u v : ExtForm) :
    iotaPlusExt (wedgeExt u v) = wedgeExt (iotaPlusExt u) (iotaPlusExt v) := by
  apply canonicalExt_ext (canonicalExt_iotaPlusExt (wedgeExt u v))
    (canonicalExt_wedgeExt (iotaPlusExt u) (iotaPlusExt v))
  intro q
  rw [coeffOf_iotaPlusExt]
  induction u with
  | nil => simp [iotaPlusExt, wedgeExt, coeffOf]
  | cons hd rest ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [iotaPlusExt, coeffOf_wedgeExt_insert_left,
      coeffOf_wedgeSingleTerm_iotaPlusExt, wedgeExt, coeffOf_addExt, Int.mul_add, ih]

private theorem cupPairing6_iotaPlusExt (u v : ExtForm) :
    cupPairing6 (iotaPlusExt u) (iotaPlusExt v) = cupPairing6 u v := by
  unfold cupPairing6
  rw [← iotaPlusExt_wedgeExt u v, coeffOf_iotaPlusExt]
  have hDet : iotaMaskSign iotaPlusFlags 4095 = 1 := rfl
  rw [hDet, Int.one_mul]

private theorem iotaPlusExt_scaleExt (s : Int) (u : ExtForm) :
    iotaPlusExt (scaleExt s u) = scaleExt s (iotaPlusExt u) := by
  apply canonicalExt_ext (canonicalExt_iotaPlusExt (scaleExt s u))
    (canonicalExt_scaleExt s (iotaPlusExt u))
  intro q
  rw [coeffOf_iotaPlusExt, coeffOf_scaleExt, coeffOf_scaleExt, coeffOf_iotaPlusExt]
  ac_rfl

private theorem iotaPlusExt_addExt_canonical (u : ExtForm) {v : ExtForm}
    (hv : CanonicalExt v) (hIv : iotaPlusExt v = v) :
    iotaPlusExt (addExt u v) = addExt (iotaPlusExt u) v := by
  apply canonicalExt_ext (canonicalExt_iotaPlusExt (addExt u v))
    (canonicalExt_addExt (iotaPlusExt u) hv)
  intro q
  rw [coeffOf_iotaPlusExt, coeffOf_addExt, Int.mul_add, ← coeffOf_iotaPlusExt,
    ← coeffOf_iotaPlusExt q v, hIv, coeffOf_addExt]

-- ============================================================================
-- Eisenstein Order-3 Automorphism `liftJExt` (`T1`, `T2`, `T6`) Isometries & Wedge
-- ============================================================================

private def jMat2 (b a : Nat) : Int :=
  match b % 4, a % 4 with
  | 0, 0 => 1
  | 1, 2 => -1
  | 2, 1 => 1
  | 2, 2 => -1
  | 3, 3 => 1
  | _, _ => 0

private def jMatPairs : Nat → Nat → Nat → Int
  | 0, q, m => if q = m then 1 else 0
  | k + 1, q, m => jMat2 (q % 4) (m % 4) * jMatPairs k (q / 4) (m / 4)

private theorem coeffOf_pushJPairStep (q a : Nat) :
    ∀ (upper : List (Nat × Int)) (acc : ExtForm),
      coeffOf q (pushJPairStep a upper acc) =
        jMat2 (q % 4) (a % 4) * coeffOf (q / 4) upper + coeffOf q acc
  | [], acc => by simp [pushJPairStep, coeffOf]
  | (qUp, cUp) :: rest, acc => by
    have hq : q % 4 < 4 := Nat.mod_lt q four_pos
    have ha : a % 4 < 4 := Nat.mod_lt a four_pos
    simp only [pushJPairStep]
    have ih := coeffOf_pushJPairStep q a rest acc
    have h0 := eq_add_mul_four_iff q 0 qUp (by decide)
    have h1 := eq_add_mul_four_iff q 1 qUp (by decide)
    have h2 := eq_add_mul_four_iff q 2 qUp (by decide)
    have h3 := eq_add_mul_four_iff q 3 qUp (by decide)
    rw [Nat.zero_add] at h0
    revert ha ih
    generalize a % 4 = ra
    intro ha ih
    match ra with
    | 0 =>
      simp only [coeffOf_insertTerm, ih, coeffOf, jMat2, Nat.mod_eq_of_lt hq]
      if hEq0 : q = 4 * qUp then
        have hmd := h0.mp hEq0
        rw [hmd.1, hmd.2]
        simp [hEq0]; try omega
      else if hq4 : q % 4 = 0 then
        have hneDiv : ¬ (q / 4 = qUp) := fun hd => hEq0 (h0.mpr ⟨hq4, hd⟩)
        simp [hEq0, hq4, hneDiv]; try omega
      else
        revert hq hq4; generalize q % 4 = rq; intro hq hq4
        match rq with
        | 0 => exact False.elim (hq4 rfl)
        | 1 | 2 | 3 => simp [hEq0]; try omega
        | n + 4 => exact False.elim (not_lt_four_of_add_four n hq)
    | 1 =>
      simp only [coeffOf_insertTerm, ih, coeffOf, jMat2, Nat.mod_eq_of_lt hq]
      if hEq2 : q = 2 + 4 * qUp then
        have hmd := h2.mp hEq2
        rw [hmd.1, hmd.2]
        simp [hEq2]; try omega
      else if hq4 : q % 4 = 2 then
        have hneDiv : ¬ (q / 4 = qUp) := fun hd => hEq2 (h2.mpr ⟨hq4, hd⟩)
        simp [hEq2, hq4, hneDiv]; try omega
      else
        revert hq hq4; generalize q % 4 = rq; intro hq hq4
        match rq with
        | 0 | 1 | 3 => simp [hEq2]; try omega
        | 2 => exact False.elim (hq4 rfl)
        | n + 4 => exact False.elim (not_lt_four_of_add_four n hq)
    | 2 =>
      simp only [coeffOf_insertTerm, ih, coeffOf, jMat2, Nat.mod_eq_of_lt hq]
      if hEq1 : q = 1 + 4 * qUp then
        have hmd1 := h1.mp hEq1
        rw [hmd1.1, hmd1.2]
        simp [hEq1]; try omega
      else if hEq2 : q = 2 + 4 * qUp then
        have hmd2 := h2.mp hEq2
        rw [hmd2.1, hmd2.2]
        simp [hEq2]; try omega
      else
        have h1' := h1
        have h2' := h2
        revert hq h1' h2'; generalize q % 4 = rq; intro hq h1' h2'
        match rq with
        | 0 | 3 => simp [hEq1, hEq2]; try omega
        | 1 =>
          have hneDiv : ¬ (q / 4 = qUp) := fun hd => hEq1 (h1'.mpr ⟨rfl, hd⟩)
          simp [hEq1, hEq2, hneDiv]; try omega
        | 2 =>
          have hneDiv : ¬ (q / 4 = qUp) := fun hd => hEq2 (h2'.mpr ⟨rfl, hd⟩)
          simp [hEq1, hEq2, hneDiv]; try omega
        | n + 4 => exact False.elim (not_lt_four_of_add_four n hq)
    | 3 =>
      simp only [coeffOf_insertTerm, ih, coeffOf, jMat2, Nat.mod_eq_of_lt hq]
      if hEq3 : q = 3 + 4 * qUp then
        have hmd := h3.mp hEq3
        rw [hmd.1, hmd.2]
        simp [hEq3]; try omega
      else if hq4 : q % 4 = 3 then
        have hneDiv : ¬ (q / 4 = qUp) := fun hd => hEq3 (h3.mpr ⟨hq4, hd⟩)
        simp [hEq3, hq4, hneDiv]; try omega
      else
        revert hq hq4; generalize q % 4 = rq; intro hq hq4
        match rq with
        | 0 | 1 | 2 => simp [hEq3]; try omega
        | 3 => exact False.elim (hq4 rfl)
        | n + 4 => exact False.elim (not_lt_four_of_add_four n hq)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)

private theorem coeffOf_liftJMaskPairs :
    ∀ (k q m : Nat) (c : Int),
      coeffOf q (liftJMaskPairs k m c) = jMatPairs k q m * c
  | 0, q, m, c => by
    simp only [liftJMaskPairs, jMatPairs, coeffOf_insertTerm, coeffOf]
    split <;> omega
  | k + 1, q, m, c => by
    simp only [liftJMaskPairs, jMatPairs, coeffOf_pushJPairStep,
      Nat.mod_mod, coeffOf_liftJMaskPairs k (q / 4) (m / 4) c, coeffOf]
    ac_rfl

private def jGramRight (r1 a2 : Nat) : Int :=
  match a2 % 4 with
  | 0 => gramPair2 r1 0
  | 1 => gramPair2 r1 2
  | 2 => -gramPair2 r1 1 - gramPair2 r1 2
  | _ => gramPair2 r1 3

private def jGramBoth (a1 a2 : Nat) : Int :=
  match a1 % 4 with
  | 0 => jGramRight 0 a2
  | 1 => jGramRight 2 a2
  | 2 => -jGramRight 1 a2 - jGramRight 2 a2
  | _ => jGramRight 3 a2

private theorem jGramBoth_eq_gramPair2 (a1 a2 : Nat) :
    jGramBoth a1 a2 = gramPair2 a1 a2 := by
  have h1 : a1 % 4 < 4 := Nat.mod_lt a1 four_pos
  have h2 : a2 % 4 < 4 := Nat.mod_lt a2 four_pos
  unfold jGramBoth jGramRight gramPair2
  revert h1 h2
  generalize a1 % 4 = r1
  generalize a2 % 4 = r2
  intro h1 h2
  match r1 with
  | 0 => match r2 with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
  | 1 => match r2 with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
  | 2 => match r2 with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
  | 3 => match r2 with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
  | n + 4 => exact False.elim (not_lt_four_of_add_four n h1)

private theorem gramSingleMaskK_pushJPairStep (k r1 q1 a2 : Nat) (hr1 : r1 < 4) :
    ∀ (u2 : ExtForm) (acc2 : ExtForm),
      gramSingleMaskK (k + 1) (r1 + 4 * q1) (pushJPairStep a2 u2 acc2) =
        jGramRight r1 a2 * gramSingleMaskK k q1 u2 +
          gramSingleMaskK (k + 1) (r1 + 4 * q1) acc2
  | [], acc2 => by simp [pushJPairStep, gramSingleMaskK]
  | (q2, c2) :: rest, acc2 => by
    have ha2 : a2 % 4 < 4 := Nat.mod_lt a2 four_pos
    simp only [pushJPairStep]
    have ih := gramSingleMaskK_pushJPairStep k r1 q1 a2 hr1 rest acc2
    have hm0 : (4 * q2) % 4 = 0 := by
      have h := mod_four_of_add_mul 0 q2 (by decide); rw [Nat.zero_add] at h; exact h
    have hd0 : (4 * q2) / 4 = q2 := by
      have h := div_four_of_add_mul 0 q2 (by decide); rw [Nat.zero_add] at h; exact h
    unfold jGramRight at ih ⊢
    revert ha2 ih
    generalize a2 % 4 = ra2
    intro ha2 ih
    match ra2 with
    | 0 =>
      simp only [gramSingleMaskK_insertTerm, gramMasksPairs,
        mod_four_of_add_mul r1 q1 hr1, div_four_of_add_mul r1 q1 hr1,
        hm0, hd0, ih, gramSingleMaskK, Int.mul_add]
      have hAlg : gramPair2 r1 0 * gramMasksPairs k q1 q2 * c2 =
          gramPair2 r1 0 * (gramMasksPairs k q1 q2 * c2) := by ac_rfl
      rw [hAlg]; omega
    | 1 =>
      simp only [gramSingleMaskK_insertTerm, gramMasksPairs,
        mod_four_of_add_mul r1 q1 hr1, div_four_of_add_mul r1 q1 hr1,
        mod_four_of_add_mul 2 q2 (by decide), div_four_of_add_mul 2 q2 (by decide),
        ih, gramSingleMaskK, Int.mul_add]
      have hAlg : gramPair2 r1 2 * gramMasksPairs k q1 q2 * c2 =
          gramPair2 r1 2 * (gramMasksPairs k q1 q2 * c2) := by ac_rfl
      rw [hAlg]; omega
    | 2 =>
      simp only [gramSingleMaskK_insertTerm, gramMasksPairs,
        mod_four_of_add_mul r1 q1 hr1, div_four_of_add_mul r1 q1 hr1,
        mod_four_of_add_mul 1 q2 (by decide), div_four_of_add_mul 1 q2 (by decide),
        mod_four_of_add_mul 2 q2 (by decide), div_four_of_add_mul 2 q2 (by decide),
        ih, gramSingleMaskK, Int.mul_add]
      have hAlg1 : gramPair2 r1 1 * gramMasksPairs k q1 q2 * (-c2) =
          -(gramPair2 r1 1 * (gramMasksPairs k q1 q2 * c2)) := by
        rw [Int.mul_neg]; ac_rfl
      have hAlg2 : gramPair2 r1 2 * gramMasksPairs k q1 q2 * (-c2) =
          -(gramPair2 r1 2 * (gramMasksPairs k q1 q2 * c2)) := by
        rw [Int.mul_neg]; ac_rfl
      rw [hAlg1, hAlg2]
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
      omega
    | 3 =>
      simp only [gramSingleMaskK_insertTerm, gramMasksPairs,
        mod_four_of_add_mul r1 q1 hr1, div_four_of_add_mul r1 q1 hr1,
        mod_four_of_add_mul 3 q2 (by decide), div_four_of_add_mul 3 q2 (by decide),
        ih, gramSingleMaskK, Int.mul_add]
      have hAlg : gramPair2 r1 3 * gramMasksPairs k q1 q2 * c2 =
          gramPair2 r1 3 * (gramMasksPairs k q1 q2 * c2) := by ac_rfl
      rw [hAlg]; omega
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha2)

private theorem gramExtK_pushJPairStep (k a1 a2 : Nat) (u2 : ExtForm) :
    ∀ (u1 : ExtForm) (acc1 : ExtForm),
      gramExtK (k + 1) (pushJPairStep a1 u1 acc1) (pushJPairStep a2 u2 []) =
        jGramBoth a1 a2 * gramExtK k u1 u2 +
          gramExtK (k + 1) acc1 (pushJPairStep a2 u2 [])
  | [], acc1 => by simp [pushJPairStep, gramExtK]
  | (q1, c1) :: rest, acc1 => by
    have ha1 : a1 % 4 < 4 := Nat.mod_lt a1 four_pos
    conv => lhs; arg 2; unfold pushJPairStep
    try dsimp only
    have ih := gramExtK_pushJPairStep k a1 a2 u2 rest acc1
    have h0eq : 4 * q1 = 0 + 4 * q1 := (Nat.zero_add _).symm
    unfold jGramBoth at ih ⊢
    revert ha1 ih
    generalize a1 % 4 = ra1
    intro ha1 ih
    match ra1 with
    | 0 =>
      simp only []
      rw [h0eq]
      simp only [gramExtK_insertTerm_left,
        gramSingleMaskK_pushJPairStep k 0 q1 a2 (by decide) u2 [],
        ih, gramExtK]
      have hZ : gramSingleMaskK (k + 1) (0 + 4 * q1) [] = 0 := rfl
      rw [hZ, Int.add_zero, Int.mul_add]
      have hAlg : c1 * (jGramRight 0 a2 * gramSingleMaskK k q1 u2) =
          jGramRight 0 a2 * (c1 * gramSingleMaskK k q1 u2) := by ac_rfl
      rw [hAlg]; omega
    | 1 =>
      simp only [gramExtK_insertTerm_left,
        gramSingleMaskK_pushJPairStep k 2 q1 a2 (by decide) u2 [],
        ih, gramExtK]
      have hZ : gramSingleMaskK (k + 1) (2 + 4 * q1) [] = 0 := rfl
      rw [hZ, Int.add_zero, Int.mul_add]
      have hAlg : c1 * (jGramRight 2 a2 * gramSingleMaskK k q1 u2) =
          jGramRight 2 a2 * (c1 * gramSingleMaskK k q1 u2) := by ac_rfl
      rw [hAlg]; omega
    | 2 =>
      simp only [gramExtK_insertTerm_left,
        gramSingleMaskK_pushJPairStep k 1 q1 a2 (by decide) u2 [],
        gramSingleMaskK_pushJPairStep k 2 q1 a2 (by decide) u2 [],
        ih, gramExtK]
      have hZ1 : gramSingleMaskK (k + 1) (1 + 4 * q1) [] = 0 := rfl
      have hZ2 : gramSingleMaskK (k + 1) (2 + 4 * q1) [] = 0 := rfl
      rw [hZ1, hZ2, Int.add_zero, Int.add_zero, Int.mul_add]
      have hAlg1 : (-c1) * (jGramRight 1 a2 * gramSingleMaskK k q1 u2) =
          -(jGramRight 1 a2 * (c1 * gramSingleMaskK k q1 u2)) := by
        rw [Int.neg_mul]; ac_rfl
      have hAlg2 : (-c1) * (jGramRight 2 a2 * gramSingleMaskK k q1 u2) =
          -(jGramRight 2 a2 * (c1 * gramSingleMaskK k q1 u2)) := by
        rw [Int.neg_mul]; ac_rfl
      rw [hAlg1, hAlg2]
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
      omega
    | 3 =>
      simp only [gramExtK_insertTerm_left,
        gramSingleMaskK_pushJPairStep k 3 q1 a2 (by decide) u2 [],
        ih, gramExtK]
      have hZ : gramSingleMaskK (k + 1) (3 + 4 * q1) [] = 0 := rfl
      rw [hZ, Int.add_zero, Int.mul_add]
      have hAlg : c1 * (jGramRight 3 a2 * gramSingleMaskK k q1 u2) =
          jGramRight 3 a2 * (c1 * gramSingleMaskK k q1 u2) := by ac_rfl
      rw [hAlg]; omega
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha1)

private theorem gramExtK_liftJMaskPairs :
    ∀ (k m1 m2 : Nat) (c1 c2 : Int),
      gramExtK k (liftJMaskPairs k m1 c1) (liftJMaskPairs k m2 c2) =
        c1 * (gramMasksPairs k m1 m2 * c2)
  | 0, m1, m2, c1, c2 => by
    simp only [liftJMaskPairs, gramExtK_insertTerm_left, gramSingleMaskK_insertTerm,
      gramSingleMaskK, gramExtK, Int.add_zero]
  | k + 1, m1, m2, c1, c2 => by
    simp only [liftJMaskPairs, gramExtK_pushJPairStep, jGramBoth_eq_gramPair2,
      gramExtK_liftJMaskPairs k (m1 / 4) (m2 / 4) c1 c2, gramExtK, Int.add_zero, gramMasksPairs]
    ac_rfl

private theorem gramExt_liftJExt (u v : ExtForm) :
    gramExt (liftJExt u) (liftJExt v) = gramExt u v := by
  rw [← gramExtK_six, ← gramExtK_six u v]
  induction u with
  | nil => rfl
  | cons hd r1 ih1 =>
    rcases hd with ⟨m1, c1⟩
    simp only [liftJExt, gramExtK_add_left, ih1, gramExtK]
    have hLeft : gramExtK 6 (liftJMaskPairs 6 m1 c1) (liftJExt v) =
        c1 * gramSingleMaskK 6 m1 v := by
      clear ih1
      induction v with
      | nil => simp [liftJExt, gramExtK_nil_right, gramSingleMaskK]
      | cons hd2 r2 ih2 =>
        rcases hd2 with ⟨m2, c2⟩
        simp only [liftJExt, gramExtK_add_right, gramExtK_liftJMaskPairs,
          ih2, gramSingleMaskK, Int.mul_add]
    rw [hLeft]

-- Now prove `liftJExt (wedgeExt u v) = wedgeExt (liftJExt u) (liftJExt v)`:
private def AllPopcountPairsEq (k deg : Nat) : ExtForm → Prop
  | [] => True
  | (m, _) :: rest => popcountPairs k m = deg ∧ AllPopcountPairsEq k deg rest

private theorem allPopcountPairsEq_insertTerm {k deg m : Nat} (c : Int)
    (hm : popcountPairs k m = deg) :
    ∀ {u : ExtForm}, AllPopcountPairsEq k deg u → AllPopcountPairsEq k deg (insertTerm m c u)
  | [], _ => by
    unfold insertTerm
    split
    · trivial
    · exact ⟨hm, trivial⟩
  | (m0, c0) :: rest, ⟨hHead, hTail⟩ => by
    unfold insertTerm
    split
    · split
      · exact ⟨hHead, hTail⟩
      · exact ⟨hm, hHead, hTail⟩
    · split
      · dsimp only
        split
        · exact hTail
        · exact ⟨hHead, hTail⟩
      · exact ⟨hHead, allPopcountPairsEq_insertTerm c hm hTail⟩

private theorem allPopcountPairsEq_pushJPairStep (k a deg : Nat) :
    ∀ {u : ExtForm}, AllPopcountPairsEq k deg u →
      ∀ (acc : ExtForm), AllPopcountPairsEq (k + 1) (pairPop (a % 4) + deg) acc →
        AllPopcountPairsEq (k + 1) (pairPop (a % 4) + deg) (pushJPairStep a u acc)
  | [], _, _, hAcc => hAcc
  | (qUp, cUp) :: rest, ⟨hq, hRest⟩, acc, hAcc => by
    have ha : a % 4 < 4 := Nat.mod_lt a four_pos
    unfold pushJPairStep
    dsimp only
    have hTail := allPopcountPairsEq_pushJPairStep k a deg hRest acc hAcc
    have hm0 : (4 * qUp) % 4 = 0 := by
      have h := mod_four_of_add_mul 0 qUp (by decide); rw [Nat.zero_add] at h; exact h
    have hd0 : (4 * qUp) / 4 = qUp := by
      have h := div_four_of_add_mul 0 qUp (by decide); rw [Nat.zero_add] at h; exact h
    revert ha hTail
    generalize a % 4 = ra
    intro ha hTail
    match ra with
    | 0 =>
      apply allPopcountPairsEq_insertTerm cUp _ hTail
      simp [popcountPairs, hm0, hd0, hq, pairPop]
    | 1 =>
      apply allPopcountPairsEq_insertTerm cUp _ hTail
      simp [popcountPairs, mod_four_of_add_mul 2 qUp (by decide),
        div_four_of_add_mul 2 qUp (by decide), hq, pairPop]
    | 2 =>
      apply allPopcountPairsEq_insertTerm (-cUp) _
      · apply allPopcountPairsEq_insertTerm (-cUp) _ hTail
        simp [popcountPairs, mod_four_of_add_mul 2 qUp (by decide),
          div_four_of_add_mul 2 qUp (by decide), hq, pairPop]
      · simp [popcountPairs, mod_four_of_add_mul 1 qUp (by decide),
          div_four_of_add_mul 1 qUp (by decide), hq, pairPop]
    | 3 =>
      apply allPopcountPairsEq_insertTerm cUp _ hTail
      simp [popcountPairs, mod_four_of_add_mul 3 qUp (by decide),
        div_four_of_add_mul 3 qUp (by decide), hq, pairPop]
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)

private theorem allPopcountPairsEq_liftJMaskPairs :
    ∀ (k m : Nat) (c : Int), AllPopcountPairsEq k (popcountPairs k m) (liftJMaskPairs k m c)
  | 0, m, c => allPopcountPairsEq_insertTerm c rfl trivial
  | k + 1, m, c => by
    simp only [liftJMaskPairs, popcountPairs]
    have h := allPopcountPairsEq_pushJPairStep k (m % 4) (popcountPairs k (m / 4))
      (allPopcountPairsEq_liftJMaskPairs k (m / 4) c) [] trivial
    rw [Nat.mod_mod] at h
    exact h

private def jWedgeRight (b r1 a2 : Nat) : Int :=
  match a2 % 4 with
  | 0 => if b % 4 = pairOr r1 0 then pairWedgeSign r1 0 else 0
  | 1 => if b % 4 = pairOr r1 2 then pairWedgeSign r1 2 else 0
  | 2 =>
    -(if b % 4 = pairOr r1 1 then pairWedgeSign r1 1 else 0) -
    (if b % 4 = pairOr r1 2 then pairWedgeSign r1 2 else 0)
  | _ => if b % 4 = pairOr r1 3 then pairWedgeSign r1 3 else 0

private def jWedgeBoth (b a1 a2 : Nat) : Int :=
  match a1 % 4 with
  | 0 => jWedgeRight b 0 a2
  | 1 => jWedgeRight b 2 a2
  | 2 => -jWedgeRight b 1 a2 - jWedgeRight b 2 a2
  | _ => jWedgeRight b 3 a2

private theorem jWedgeBoth_eq_jMat2_pairOr (b a1 a2 : Nat) :
    jWedgeBoth b a1 a2 = jMat2 (b % 4) (pairOr (a1 % 4) (a2 % 4)) * pairWedgeSign (a1 % 4) (a2 % 4) := by
  have hb : b % 4 < 4 := Nat.mod_lt b four_pos
  have h1 : a1 % 4 < 4 := Nat.mod_lt a1 four_pos
  have h2 : a2 % 4 < 4 := Nat.mod_lt a2 four_pos
  unfold jWedgeBoth jWedgeRight jMat2
  revert hb h1 h2
  generalize b % 4 = rb
  generalize a1 % 4 = r1
  generalize a2 % 4 = r2
  intro hb h1 h2
  match rb with
  | 0 =>
    match r1 with
    | 0 | 1 | 2 | 3 =>
      match r2 with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n h1)
  | 1 =>
    match r1 with
    | 0 | 1 | 2 | 3 =>
      match r2 with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n h1)
  | 2 =>
    match r1 with
    | 0 | 1 | 2 | 3 =>
      match r2 with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n h1)
  | 3 =>
    match r1 with
    | 0 | 1 | 2 | 3 =>
      match r2 with
      | 0 | 1 | 2 | 3 => rfl
      | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n h1)
  | nb + 4 => exact False.elim (not_lt_four_of_add_four nb hb)

private theorem coeffOf_wedgeSingleTermK_step_term
    (k q r1 q1 r2 q2 : Nat) (hr1 : r1 < 4) (hr2 : r2 < 4) (d1 d2 : Int) :
    (if q = orPairs (k + 1) (r1 + 4 * q1) (r2 + 4 * q2)
      then wedgeSignPairs (k + 1) (r1 + 4 * q1) (r2 + 4 * q2) * d1 * d2 else 0) =
    (if q % 4 = pairOr r1 r2 then pairWedgeSign r1 r2 else 0) *
      (if (popcountPairs k q1 * pairPop r2) % 2 == 1 then (-1 : Int) else 1) *
      (if q / 4 = orPairs k q1 q2 then wedgeSignPairs k q1 q2 * d1 * d2 else 0) := by
  have hor : pairOr r1 r2 < 4 := pairOr_lt_four r1 r2 hr1 hr2
  simp only [orPairs, wedgeSignPairs,
    mod_four_of_add_mul r1 q1 hr1, div_four_of_add_mul r1 q1 hr1,
    mod_four_of_add_mul r2 q2 hr2, div_four_of_add_mul r2 q2 hr2]
  have hEqIff := eq_add_mul_four_iff q (pairOr r1 r2) (orPairs k q1 q2) hor
  if hEq : q = pairOr r1 r2 + 4 * orPairs k q1 q2 then
    have hmd := hEqIff.mp hEq
    rw [hmd.1, hmd.2]
    simp only [hEq, ↓reduceIte]
    ac_rfl
  else if hm : q % 4 = pairOr r1 r2 then
    have hd : ¬ (q / 4 = orPairs k q1 q2) := fun h => hEq (hEqIff.mpr ⟨hm, h⟩)
    simp [hEq, hm, hd]
  else
    simp [hEq, hm]

private theorem coeffOf_wedgeSingleTermK_pushJPairStep
    (k q r1 q1 a2 p1 : Nat) (hr1 : r1 < 4) (hp1 : popcountPairs k q1 = p1) (d1 : Int) :
    ∀ (u2 : ExtForm) (acc2 : ExtForm),
      coeffOf q (wedgeSingleTermK (k + 1) (r1 + 4 * q1) d1 (pushJPairStep a2 u2 acc2)) =
        jWedgeRight q r1 a2 *
          (if (p1 * pairPop (a2 % 4)) % 2 == 1 then (-1 : Int) else 1) *
          coeffOf (q / 4) (wedgeSingleTermK k q1 d1 u2) +
        coeffOf q (wedgeSingleTermK (k + 1) (r1 + 4 * q1) d1 acc2)
  | [], acc2 => by simp [pushJPairStep, wedgeSingleTermK, coeffOf]
  | (q2, c2) :: rest, acc2 => by
    have ha2 : a2 % 4 < 4 := Nat.mod_lt a2 four_pos
    simp only [pushJPairStep]
    have ih := coeffOf_wedgeSingleTermK_pushJPairStep k q r1 q1 a2 p1 hr1 hp1 d1 rest acc2
    have h0eq : 4 * q2 = 0 + 4 * q2 := (Nat.zero_add _).symm
    unfold jWedgeRight at ih ⊢
    revert ha2 ih
    generalize a2 % 4 = ra2
    intro ha2 ih
    match ra2 with
    | 0 =>
      rw [h0eq]
      simp only [coeffOf_wedgeSingleTermK_insert_right,
        coeffOf_wedgeSingleTermK_step_term k q r1 q1 0 q2 hr1 (by decide) d1 c2,
        hp1, pairPop, ih, wedgeSingleTermK, coeffOf_insertTerm, Int.mul_add]
      omega
    | 1 =>
      simp only [coeffOf_wedgeSingleTermK_insert_right,
        coeffOf_wedgeSingleTermK_step_term k q r1 q1 2 q2 hr1 (by decide) d1 c2,
        hp1, pairPop, ih, wedgeSingleTermK, coeffOf_insertTerm, Int.mul_add]
      omega
    | 2 =>
      simp only [coeffOf_wedgeSingleTermK_insert_right,
        coeffOf_wedgeSingleTermK_step_term k q r1 q1 1 q2 hr1 (by decide) d1 (-c2),
        coeffOf_wedgeSingleTermK_step_term k q r1 q1 2 q2 hr1 (by decide) d1 (-c2),
        hp1, pairPop, ih, wedgeSingleTermK, coeffOf_insertTerm, Int.mul_add]
      have hwNeg :
          (if q / 4 = orPairs k q1 q2 then wedgeSignPairs k q1 q2 * d1 * (-c2) else 0) =
            -(if q / 4 = orPairs k q1 q2 then wedgeSignPairs k q1 q2 * d1 * c2 else 0) := by
        split <;> simp [Int.mul_neg]
      rw [hwNeg]
      simp only [Int.mul_neg, Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
      omega
    | 3 =>
      simp only [coeffOf_wedgeSingleTermK_insert_right,
        coeffOf_wedgeSingleTermK_step_term k q r1 q1 3 q2 hr1 (by decide) d1 c2,
        hp1, pairPop, ih, wedgeSingleTermK, coeffOf_insertTerm, Int.mul_add]
      omega
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha2)

private theorem coeffOf_wedgeExtK_pushJPairStep
    (k q a1 a2 p1 : Nat) (u2 : ExtForm) :
    ∀ (u1 : ExtForm), AllPopcountPairsEq k p1 u1 →
      ∀ (acc1 : ExtForm),
        coeffOf q (wedgeExtK (k + 1) (pushJPairStep a1 u1 acc1) (pushJPairStep a2 u2 [])) =
          jWedgeBoth q a1 a2 *
            (if (p1 * pairPop (a2 % 4)) % 2 == 1 then (-1 : Int) else 1) *
            coeffOf (q / 4) (wedgeExtK k u1 u2) +
          coeffOf q (wedgeExtK (k + 1) acc1 (pushJPairStep a2 u2 []))
  | [], _, acc1 => by simp [pushJPairStep, wedgeExtK, coeffOf]
  | (q1, c1) :: rest, ⟨hq1, hRest⟩, acc1 => by
    have ha1 : a1 % 4 < 4 := Nat.mod_lt a1 four_pos
    conv => lhs; arg 2; arg 2; unfold pushJPairStep
    try dsimp only
    have ih := coeffOf_wedgeExtK_pushJPairStep k q a1 a2 p1 u2 rest hRest acc1
    have h0eq : 4 * q1 = 0 + 4 * q1 := (Nat.zero_add _).symm
    unfold jWedgeBoth at ih ⊢
    revert ha1 ih
    generalize a1 % 4 = ra1
    intro ha1 ih
    match ra1 with
    | 0 =>
      simp only []
      rw [h0eq]
      simp only [coeffOf_wedgeExtK_insert_left,
        coeffOf_wedgeSingleTermK_pushJPairStep k q 0 q1 a2 p1 (by decide) hq1 c1 u2 [],
        ih, wedgeExtK, coeffOf_addExt, Int.mul_add]
      have hZ : coeffOf q (wedgeSingleTermK (k + 1) (0 + 4 * q1) c1 []) = 0 := rfl
      rw [hZ]; omega
    | 1 =>
      simp only [coeffOf_wedgeExtK_insert_left,
        coeffOf_wedgeSingleTermK_pushJPairStep k q 2 q1 a2 p1 (by decide) hq1 c1 u2 [],
        ih, wedgeExtK, coeffOf_addExt, Int.mul_add]
      have hZ : coeffOf q (wedgeSingleTermK (k + 1) (2 + 4 * q1) c1 []) = 0 := rfl
      rw [hZ]; omega
    | 2 =>
      simp only [coeffOf_wedgeExtK_insert_left,
        coeffOf_wedgeSingleTermK_pushJPairStep k q 1 q1 a2 p1 (by decide) hq1 (-c1) u2 [],
        coeffOf_wedgeSingleTermK_pushJPairStep k q 2 q1 a2 p1 (by decide) hq1 (-c1) u2 [],
        ih, wedgeExtK, coeffOf_addExt, Int.mul_add]
      have hZ1 : coeffOf q (wedgeSingleTermK (k + 1) (1 + 4 * q1) (-c1) []) = 0 := rfl
      have hZ2 : coeffOf q (wedgeSingleTermK (k + 1) (2 + 4 * q1) (-c1) []) = 0 := rfl
      have hNegC : coeffOf (q / 4) (wedgeSingleTermK k q1 (-c1) u2) =
          -coeffOf (q / 4) (wedgeSingleTermK k q1 c1 u2) := by
        have hEqNeg : (-c1) = (-1) * c1 := by omega
        rw [hEqNeg, coeffOf_wedgeSingleTermK_scale_left]
        omega
      rw [hZ1, hZ2, hNegC]
      simp only [Int.mul_neg, Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
      omega
    | 3 =>
      simp only [coeffOf_wedgeExtK_insert_left,
        coeffOf_wedgeSingleTermK_pushJPairStep k q 3 q1 a2 p1 (by decide) hq1 c1 u2 [],
        ih, wedgeExtK, coeffOf_addExt, Int.mul_add]
      have hZ : coeffOf q (wedgeSingleTermK (k + 1) (3 + 4 * q1) c1 []) = 0 := rfl
      rw [hZ]; omega
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha1)

private theorem coeffOf_wedgeExtK_liftJMaskPairs :
    ∀ (k q m1 m2 : Nat) (c1 c2 : Int),
      coeffOf q (wedgeExtK k (liftJMaskPairs k m1 c1) (liftJMaskPairs k m2 c2)) =
        coeffOf q (liftJMaskPairs k (orPairs k m1 m2) (wedgeSignPairs k m1 m2 * c1 * c2))
  | 0, q, m1, m2, c1, c2 => by
    simp only [liftJMaskPairs, coeffOf_wedgeExtK_insert_left,
      coeffOf_wedgeSingleTermK_insert_right, wedgeSingleTermK, wedgeExtK, coeffOf,
      coeffOf_insertTerm]
    omega
  | k + 1, q, m1, m2, c1, c2 => by
    have ha1 : m1 % 4 < 4 := Nat.mod_lt m1 four_pos
    have ha2 : m2 % 4 < 4 := Nat.mod_lt m2 four_pos
    have hor : pairOr (m1 % 4) (m2 % 4) < 4 := pairOr_lt_four (m1 % 4) (m2 % 4) ha1 ha2
    have hPop1 := allPopcountPairsEq_liftJMaskPairs k (m1 / 4) c1
    rw [coeffOf_liftJMaskPairs]
    simp only [liftJMaskPairs,
      coeffOf_wedgeExtK_pushJPairStep k q (m1 % 4) (m2 % 4) (popcountPairs k (m1 / 4))
        (liftJMaskPairs k (m2 / 4) c2) (liftJMaskPairs k (m1 / 4) c1) hPop1 [],
      Nat.mod_mod, jWedgeBoth_eq_jMat2_pairOr,
      coeffOf_wedgeExtK_liftJMaskPairs k (q / 4) (m1 / 4) (m2 / 4) c1 c2,
      coeffOf_liftJMaskPairs, wedgeExtK, coeffOf, Int.add_zero]
    simp only [orPairs, wedgeSignPairs, jMatPairs,
      mod_four_of_add_mul (pairOr (m1 % 4) (m2 % 4)) (orPairs k (m1 / 4) (m2 / 4)) hor,
      div_four_of_add_mul (pairOr (m1 % 4) (m2 % 4)) (orPairs k (m1 / 4) (m2 / 4)) hor]
    ac_rfl

private theorem coeffOf_liftJExt (q : Nat) :
    ∀ u : ExtForm, coeffOf q (liftJExt u) =
      match u with
      | [] => 0
      | (m, c) :: rest => jMatPairs 6 q m * c + coeffOf q (liftJExt rest)
  | [] => rfl
  | (m, c) :: rest => by
    simp only [liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs]

private theorem coeffOf_liftJExt_insertTerm (q m : Nat) (c : Int) :
    ∀ u : ExtForm,
      coeffOf q (liftJExt (insertTerm m c u)) = jMatPairs 6 q m * c + coeffOf q (liftJExt u)
  | [] => by
    unfold insertTerm
    split
    · next hc => subst hc; simp [liftJExt, coeffOf]
    · simp [liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs, coeffOf]
  | (m0, c0) :: rest => by
    unfold insertTerm
    split
    · split
      · next hc => subst hc; simp [Int.mul_zero]
      · simp [liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs]
    · split
      · next hEq =>
        subst hEq
        dsimp only
        split
        · next hs =>
          simp only [liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs]
          have hZero : jMatPairs 6 q m * (c + c0) = 0 := by rw [hs, Int.mul_zero]
          rw [Int.mul_add] at hZero
          omega
        · simp only [liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs, Int.mul_add]
          omega
      · simp only [liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs,
          coeffOf_liftJExt_insertTerm q m c rest]
        omega

private theorem coeffOf_liftJExt_addExt (q : Nat) :
    ∀ (u v : ExtForm), coeffOf q (liftJExt (addExt u v)) =
      coeffOf q (liftJExt u) + coeffOf q (liftJExt v)
  | [], _ => by simp [addExt, liftJExt, coeffOf]
  | (m, c) :: rest, v => by
    simp only [addExt, coeffOf_liftJExt_insertTerm, liftJExt, coeffOf_addExt,
      coeffOf_liftJMaskPairs, coeffOf_liftJExt_addExt q rest v]
    omega

private theorem liftJExt_wedgeExt (u v : ExtForm) :
    liftJExt (wedgeExt u v) = wedgeExt (liftJExt u) (liftJExt v) := by
  apply canonicalExt_ext (canonicalExt_liftJExt (wedgeExt u v))
    (canonicalExt_wedgeExt (liftJExt u) (liftJExt v))
  intro q
  rw [← wedgeExtK_six (liftJExt u) (liftJExt v)]
  induction u with
  | nil => simp [liftJExt, wedgeExt, wedgeExtK, coeffOf]
  | cons hd r1 ih1 =>
    rcases hd with ⟨m1, c1⟩
    simp only [wedgeExt, liftJExt, coeffOf_liftJExt_addExt, coeffOf_wedgeExtK_add_left, ih1]
    have hTerm : coeffOf q (liftJExt (wedgeSingleTerm m1 c1 v)) =
        coeffOf q (wedgeExtK 6 (liftJMaskPairs 6 m1 c1) (liftJExt v)) := by
      clear ih1
      induction v with
      | nil =>
        have hR0 : ∀ w : ExtForm, coeffOf q (wedgeExtK 6 w []) = 0 := by
          intro w; induction w with
          | nil => rfl
          | cons _ rw ihw => simp [wedgeExtK, coeffOf_addExt, wedgeSingleTermK, coeffOf, ihw]
        simp [wedgeSingleTerm, liftJExt, coeffOf, hR0]
      | cons hd2 r2 ih2 =>
        rcases hd2 with ⟨m2, c2⟩
        simp only [wedgeSingleTerm, coeffOf_liftJExt_insertTerm, liftJExt,
          coeffOf_wedgeExtK_add_right, ih2,
          coeffOf_wedgeExtK_liftJMaskPairs, coeffOf_liftJMaskPairs,
          orMasks12, wedgeSignMasks12]
    rw [hTerm]

private theorem jMat2_three_left (m : Nat) :
    jMat2 3 (m % 4) = if m % 4 = 3 then 1 else 0 := by
  have hm : m % 4 < 4 := Nat.mod_lt m four_pos
  unfold jMat2
  revert hm
  generalize m % 4 = r
  intro hm
  match r with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)

private def allOnesPairs : Nat → Nat
  | 0 => 0
  | k + 1 => 3 + 4 * allOnesPairs k

private theorem jMatPairs_allOnes :
    ∀ (k m : Nat), jMatPairs k (allOnesPairs k) m = if allOnesPairs k = m then 1 else 0
  | 0, m => rfl
  | k + 1, m => by
    simp only [jMatPairs, allOnesPairs,
      mod_four_of_add_mul 3 (allOnesPairs k) (by decide),
      div_four_of_add_mul 3 (allOnesPairs k) (by decide),
      jMat2_three_left m, jMatPairs_allOnes k (m / 4)]
    have hIff := eq_add_mul_four_iff m 3 (allOnesPairs k) (by decide)
    if hEq : 3 + 4 * allOnesPairs k = m then
      have hmd := hIff.mp hEq.symm
      rw [hmd.1, hmd.2]
      simp [hEq]
    else if hm3 : m % 4 = 3 then
      have hNeDiv : ¬ (allOnesPairs k = m / 4) := fun hd =>
        hEq (hIff.mpr ⟨hm3, hd.symm⟩).symm
      simp [hEq, hm3, hNeDiv]
    else
      simp [hEq, hm3]

private theorem jMatPairs_4095 (m : Nat) :
    jMatPairs 6 4095 m = if 4095 = m then 1 else 0 :=
  jMatPairs_allOnes 6 m

private theorem coeffOf_4095_liftJExt :
    ∀ w : ExtForm, coeffOf 4095 (liftJExt w) = coeffOf 4095 w
  | [] => rfl
  | (m, c) :: rest => by
    simp only [liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs, jMatPairs_4095,
      coeffOf_4095_liftJExt rest, coeffOf]
    split <;> omega

private theorem cupPairing6_liftJExt (u v : ExtForm) :
    cupPairing6 (liftJExt u) (liftJExt v) = cupPairing6 u v := by
  unfold cupPairing6
  rw [← liftJExt_wedgeExt u v, coeffOf_4095_liftJExt]

-- ============================================================================
-- Deligne Hodge Derivation `icScaledDeriv`: Matrix Kernel & Leibniz Rule
-- ============================================================================

private def icDerivPair2 (s : Int) (b a : Nat) : Int :=
  match b % 4, a % 4 with
  | 1, 1 => s
  | 2, 1 => 2 * s
  | 1, 2 => -2 * s
  | 2, 2 => -s
  | _, _ => 0

private def icDerivMatPairs : List Int → Nat → Nat → Int
  | [], _, _ => 0
  | s :: rest, q, m =>
    icDerivPair2 s (q % 4) (m % 4) * (if q / 4 = m / 4 then 1 else 0) +
    (if q % 4 = m % 4 then 1 else 0) * icDerivMatPairs rest (q / 4) (m / 4)

private theorem coeffOf_prependPairExt (q a : Nat) :
    ∀ (upper : List (Nat × Int)) (acc : ExtForm),
      coeffOf q (prependPairExt a upper acc) =
        (if q % 4 = a % 4 then 1 else 0) * coeffOf (q / 4) upper + coeffOf q acc
  | [], acc => by simp [prependPairExt, coeffOf]
  | (qUp, cUp) :: rest, acc => by
    have ha : a % 4 < 4 := Nat.mod_lt a four_pos
    simp only [prependPairExt, coeffOf_insertTerm,
      coeffOf_prependPairExt q a rest acc, coeffOf]
    have hEqIff := eq_add_mul_four_iff q (a % 4) qUp ha
    if hEq : q = (a % 4) + 4 * qUp then
      have hmd := hEqIff.mp hEq
      rw [hmd.1, hmd.2]
      simp only [hEq, ↓reduceIte, Int.mul_add]
      omega
    else if hm : q % 4 = a % 4 then
      have hd : ¬ (q / 4 = qUp) := fun h => hEq (hEqIff.mpr ⟨hm, h⟩)
      rw [hm]
      simp only [hEq, hd, ↓reduceIte]
      omega
    else
      simp only [hEq, hm, ↓reduceIte]
      omega

private theorem coeffOf_icScaledDerivMask :
    ∀ (pols : List Int) (q m : Nat) (c : Int),
      coeffOf q (icScaledDerivMask pols m c) = icDerivMatPairs pols q m * c
  | [], _, _, _ => by simp [icScaledDerivMask, icDerivMatPairs, coeffOf]
  | s :: rest, q, m, c => by
    have hq : q % 4 < 4 := Nat.mod_lt q four_pos
    have hm : m % 4 < 4 := Nat.mod_lt m four_pos
    unfold icScaledDerivMask icDerivMatPairs
    try dsimp only
    have hUp : coeffOf q (prependPairExt (m % 4) (icScaledDerivMask rest (m / 4) c) []) =
        (if q % 4 = m % 4 then 1 else 0) * icDerivMatPairs rest (q / 4) (m / 4) * c := by
      rw [coeffOf_prependPairExt, coeffOf_icScaledDerivMask rest (q / 4) (m / 4) c]
      have hZ : coeffOf q ([] : ExtForm) = 0 := rfl
      rw [hZ, Int.add_zero, Nat.mod_mod, Int.mul_assoc]
    have h1 := eq_add_mul_four_iff q 1 (m / 4) (by decide)
    have h2 := eq_add_mul_four_iff q 2 (m / 4) (by decide)
    revert hm hUp
    generalize m % 4 = rm
    intro hm hUp
    match rm with
    | 0 =>
      simp [hUp, icDerivPair2, Int.mul_assoc]
    | 1 =>
      simp only [coeffOf_insertTerm, hUp]
      if hEq1 : q = 1 + 4 * (m / 4) then
        have hmd1 := h1.mp hEq1
        rw [hmd1.1, hmd1.2]
        simp [hEq1, icDerivPair2, Int.add_mul]; try omega
      else if hEq2 : q = 2 + 4 * (m / 4) then
        have hmd2 := h2.mp hEq2
        rw [hmd2.1, hmd2.2]
        simp [hEq2, icDerivPair2]; try omega
      else
        have h1' := h1; have h2' := h2
        revert hq h1' h2'; generalize q % 4 = rq; intro hq h1' h2'
        match rq with
        | 0 | 3 => simp [hEq1, hEq2, icDerivPair2]
        | 1 =>
          have hd : ¬ (q / 4 = m / 4) := fun h => hEq1 (h1'.mpr ⟨rfl, h⟩)
          simp [hEq1, hEq2, hd, icDerivPair2]
        | 2 =>
          have hd : ¬ (q / 4 = m / 4) := fun h => hEq2 (h2'.mpr ⟨rfl, h⟩)
          simp [hEq1, hEq2, hd, icDerivPair2]
        | n + 4 => exact False.elim (not_lt_four_of_add_four n hq)
    | 2 =>
      simp only [coeffOf_insertTerm, hUp]
      if hEq1 : q = 1 + 4 * (m / 4) then
        have hmd1 := h1.mp hEq1
        rw [hmd1.1, hmd1.2]
        simp [hEq1, icDerivPair2]; try omega
      else if hEq2 : q = 2 + 4 * (m / 4) then
        have hmd2 := h2.mp hEq2
        rw [hmd2.1, hmd2.2]
        simp [hEq2, icDerivPair2, Int.add_mul]; try omega
      else
        have h1' := h1; have h2' := h2
        revert hq h1' h2'; generalize q % 4 = rq; intro hq h1' h2'
        match rq with
        | 0 | 3 => simp [hEq1, hEq2, icDerivPair2]
        | 1 =>
          have hd : ¬ (q / 4 = m / 4) := fun h => hEq1 (h1'.mpr ⟨rfl, h⟩)
          simp [hEq1, hEq2, hd, icDerivPair2]
        | 2 =>
          have hd : ¬ (q / 4 = m / 4) := fun h => hEq2 (h2'.mpr ⟨rfl, h⟩)
          simp [hEq1, hEq2, hd, icDerivPair2]
        | n + 4 => exact False.elim (not_lt_four_of_add_four n hq)
    | 3 =>
      simp [hUp, icDerivPair2, Int.mul_assoc]
    | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)

private theorem coeffOf_icScaledDeriv_insertTerm (pols : List Int) (q m : Nat) (c : Int) :
    ∀ u : ExtForm,
      coeffOf q (icScaledDeriv pols (insertTerm m c u)) =
        icDerivMatPairs pols q m * c + coeffOf q (icScaledDeriv pols u)
  | [] => by
    unfold insertTerm
    split
    · next hc => subst hc; simp [icScaledDeriv, coeffOf]
    · simp [icScaledDeriv, coeffOf_addExt, coeffOf_icScaledDerivMask, coeffOf]
  | (m0, c0) :: rest => by
    unfold insertTerm
    split
    · split
      · next hc => subst hc; simp [Int.mul_zero]
      · simp [icScaledDeriv, coeffOf_addExt, coeffOf_icScaledDerivMask]
    · split
      · next hEq =>
        subst hEq
        dsimp only
        split
        · next hs =>
          simp only [icScaledDeriv, coeffOf_addExt, coeffOf_icScaledDerivMask]
          have hZero : icDerivMatPairs pols q m * (c + c0) = 0 := by rw [hs, Int.mul_zero]
          rw [Int.mul_add] at hZero
          omega
        · simp only [icScaledDeriv, coeffOf_addExt, coeffOf_icScaledDerivMask, Int.mul_add]
          omega
      · simp only [icScaledDeriv, coeffOf_addExt, coeffOf_icScaledDerivMask,
          coeffOf_icScaledDeriv_insertTerm pols q m c rest]
        omega

private theorem coeffOf_icScaledDeriv_addExt (pols : List Int) (q : Nat) :
    ∀ (u v : ExtForm),
      coeffOf q (icScaledDeriv pols (addExt u v)) =
        coeffOf q (icScaledDeriv pols u) + coeffOf q (icScaledDeriv pols v)
  | [], _ => by simp [addExt, icScaledDeriv, coeffOf]
  | (m, c) :: rest, v => by
    simp only [addExt, coeffOf_icScaledDeriv_insertTerm, icScaledDeriv, coeffOf_addExt,
      coeffOf_icScaledDerivMask, coeffOf_icScaledDeriv_addExt pols q rest v]
    omega

private theorem coeffOf_icScaledDeriv_scaleExt (pols : List Int) (q : Nat) (s : Int) :
    ∀ u : ExtForm,
      coeffOf q (icScaledDeriv pols (scaleExt s u)) = s * coeffOf q (icScaledDeriv pols u)
  | [] => by simp [scaleExt, icScaledDeriv, coeffOf]
  | (m, c) :: rest => by
    simp only [scaleExt, coeffOf_icScaledDeriv_insertTerm, icScaledDeriv, coeffOf_addExt,
      coeffOf_icScaledDerivMask, coeffOf_icScaledDeriv_scaleExt pols q s rest, Int.mul_add]
    have hAlg : icDerivMatPairs pols q m * (s * c) = s * (icDerivMatPairs pols q m * c) := by ac_rfl
    rw [hAlg]

private theorem allPopcountPairsEq_prependPairExt (k a deg : Nat) :
    ∀ {u : ExtForm}, AllPopcountPairsEq k deg u →
      ∀ (acc : ExtForm), AllPopcountPairsEq (k + 1) (pairPop (a % 4) + deg) acc →
        AllPopcountPairsEq (k + 1) (pairPop (a % 4) + deg) (prependPairExt a u acc)
  | [], _, _, hAcc => hAcc
  | (qUp, cUp) :: rest, ⟨hq, hRest⟩, acc, hAcc => by
    have ha : a % 4 < 4 := Nat.mod_lt a four_pos
    unfold prependPairExt
    apply allPopcountPairsEq_insertTerm cUp _
      (allPopcountPairsEq_prependPairExt k a deg hRest acc hAcc)
    simp [popcountPairs, mod_four_of_add_mul (a % 4) qUp ha,
      div_four_of_add_mul (a % 4) qUp ha, hq]

private theorem allPopcountPairsEq_icScaledDerivMask :
    ∀ (pols : List Int) (m : Nat) (c : Int),
      AllPopcountPairsEq pols.length (popcountPairs pols.length m) (icScaledDerivMask pols m c)
  | [], _, _ => trivial
  | s :: rest, m, c => by
    have ha : m % 4 < 4 := Nat.mod_lt m four_pos
    simp only [List.length, icScaledDerivMask, popcountPairs]
    have hUp := allPopcountPairsEq_prependPairExt rest.length (m % 4)
      (popcountPairs rest.length (m / 4))
      (allPopcountPairsEq_icScaledDerivMask rest (m / 4) c) [] trivial
    rw [Nat.mod_mod] at hUp
    revert ha hUp
    generalize m % 4 = rm
    intro ha hUp
    match rm with
    | 0 | 3 => exact hUp
    | 1 =>
      apply allPopcountPairsEq_insertTerm (s * c)
      · simp [popcountPairs, mod_four_of_add_mul 1 (m / 4) (by decide),
          div_four_of_add_mul 1 (m / 4) (by decide), pairPop]
      · apply allPopcountPairsEq_insertTerm (2 * s * c) _ hUp
        simp [popcountPairs, mod_four_of_add_mul 2 (m / 4) (by decide),
          div_four_of_add_mul 2 (m / 4) (by decide), pairPop]
    | 2 =>
      apply allPopcountPairsEq_insertTerm (-2 * s * c)
      · simp [popcountPairs, mod_four_of_add_mul 1 (m / 4) (by decide),
          div_four_of_add_mul 1 (m / 4) (by decide), pairPop]
      · apply allPopcountPairsEq_insertTerm (-s * c) _ hUp
        simp [popcountPairs, mod_four_of_add_mul 2 (m / 4) (by decide),
          div_four_of_add_mul 2 (m / 4) (by decide), pairPop]
    | n + 4 => exact False.elim (not_lt_four_of_add_four n ha)

private def icLocalWedgeLeft (s : Int) (b a1 a2 : Nat) : Int :=
  match a1 % 4 with
  | 1 =>
    s * (if b % 4 = pairOr 1 (a2 % 4) then pairWedgeSign 1 (a2 % 4) else 0) +
    2 * s * (if b % 4 = pairOr 2 (a2 % 4) then pairWedgeSign 2 (a2 % 4) else 0)
  | 2 =>
    (-2 * s) * (if b % 4 = pairOr 1 (a2 % 4) then pairWedgeSign 1 (a2 % 4) else 0) +
    (-s) * (if b % 4 = pairOr 2 (a2 % 4) then pairWedgeSign 2 (a2 % 4) else 0)
  | _ => 0

private def icLocalWedgeRight (s : Int) (b a1 a2 : Nat) : Int :=
  match a2 % 4 with
  | 1 =>
    s * (if b % 4 = pairOr (a1 % 4) 1 then pairWedgeSign (a1 % 4) 1 else 0) +
    2 * s * (if b % 4 = pairOr (a1 % 4) 2 then pairWedgeSign (a1 % 4) 2 else 0)
  | 2 =>
    (-2 * s) * (if b % 4 = pairOr (a1 % 4) 1 then pairWedgeSign (a1 % 4) 1 else 0) +
    (-s) * (if b % 4 = pairOr (a1 % 4) 2 then pairWedgeSign (a1 % 4) 2 else 0)
  | _ => 0

private theorem icLocalWedge_leibniz_pair (s : Int) (b a1 a2 : Nat) :
    icLocalWedgeLeft s b a1 a2 + icLocalWedgeRight s b a1 a2 =
      icDerivPair2 s (b % 4) (pairOr (a1 % 4) (a2 % 4)) * pairWedgeSign (a1 % 4) (a2 % 4) := by
  have hb : b % 4 < 4 := Nat.mod_lt b four_pos
  have h1 : a1 % 4 < 4 := Nat.mod_lt a1 four_pos
  have h2 : a2 % 4 < 4 := Nat.mod_lt a2 four_pos
  unfold icLocalWedgeLeft icLocalWedgeRight icDerivPair2
  revert hb h1 h2
  generalize b % 4 = rb
  generalize a1 % 4 = r1
  generalize a2 % 4 = r2
  intro hb h1 h2
  match rb with
  | 0 | 1 | 2 | 3 =>
    match r1 with
    | 0 | 1 | 2 | 3 =>
      match r2 with
      | 0 | 1 | 2 | 3 =>
        simp [pairOr, pairWedgeSign]
        try omega
      | m + 4 => exact False.elim (not_lt_four_of_add_four m h2)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n h1)
  | nb + 4 => exact False.elim (not_lt_four_of_add_four nb hb)

private theorem coeffOf_wedgeExtK_prepend_left
    (k q a1 m2 p1 : Nat) (c2 : Int) :
    ∀ (u1 : ExtForm), AllPopcountPairsEq k p1 u1 →
      ∀ (acc1 : ExtForm),
        coeffOf q (wedgeExtK (k + 1) (prependPairExt a1 u1 acc1) (insertTerm m2 c2 [])) =
          (if q % 4 = pairOr (a1 % 4) (m2 % 4) then pairWedgeSign (a1 % 4) (m2 % 4) else 0) *
            (if (p1 * pairPop (m2 % 4)) % 2 == 1 then (-1 : Int) else 1) *
            coeffOf (q / 4) (wedgeExtK k u1 (insertTerm (m2 / 4) c2 [])) +
          coeffOf q (wedgeExtK (k + 1) acc1 (insertTerm m2 c2 []))
  | [], _, acc1 => by simp [prependPairExt, wedgeExtK, coeffOf]
  | (q1, d1) :: rest, ⟨hq1, hRest⟩, acc1 => by
    have ha1 : a1 % 4 < 4 := Nat.mod_lt a1 four_pos
    have ha2 : m2 % 4 < 4 := Nat.mod_lt m2 four_pos
    have hm2Eq : m2 = (m2 % 4) + 4 * (m2 / 4) := by
      rw [Nat.add_comm, Nat.div_add_mod]
    unfold prependPairExt
    simp only [coeffOf_wedgeExtK_insert_left,
      coeffOf_wedgeSingleTermK_insert_right, wedgeSingleTermK, coeffOf, Int.add_zero,
      coeffOf_wedgeExtK_prepend_left k q a1 m2 p1 c2 rest hRest acc1,
      wedgeExtK, coeffOf_addExt]
    conv =>
      lhs
      arg 1
      rw [hm2Eq]
    rw [coeffOf_wedgeSingleTermK_step_term k q (a1 % 4) q1 (m2 % 4) (m2 / 4) ha1 ha2 d1 c2,
      hq1, Int.mul_add]
    omega

private theorem coeffOf_wedgeSingleTermK_prepend_right
    (k q m1 a2 : Nat) (c1 : Int) :
    ∀ (u2 : ExtForm) (acc2 : ExtForm),
      coeffOf q (wedgeSingleTermK (k + 1) m1 c1 (prependPairExt a2 u2 acc2)) =
        (if q % 4 = pairOr (m1 % 4) (a2 % 4) then pairWedgeSign (m1 % 4) (a2 % 4) else 0) *
          (if (popcountPairs k (m1 / 4) * pairPop (a2 % 4)) % 2 == 1 then (-1 : Int) else 1) *
          coeffOf (q / 4) (wedgeSingleTermK k (m1 / 4) c1 u2) +
        coeffOf q (wedgeSingleTermK (k + 1) m1 c1 acc2)
  | [], acc2 => by simp [prependPairExt, wedgeSingleTermK, coeffOf]
  | (q2, d2) :: rest, acc2 => by
    have ha1 : m1 % 4 < 4 := Nat.mod_lt m1 four_pos
    have ha2 : a2 % 4 < 4 := Nat.mod_lt a2 four_pos
    have hm1Eq : m1 = (m1 % 4) + 4 * (m1 / 4) := by
      rw [Nat.add_comm, Nat.div_add_mod]
    unfold prependPairExt
    simp only [coeffOf_wedgeSingleTermK_insert_right,
      coeffOf_wedgeSingleTermK_prepend_right k q m1 a2 c1 rest acc2,
      wedgeSingleTermK, coeffOf_insertTerm]
    have hHead :
        (if q = orPairs (k + 1) m1 ((a2 % 4) + 4 * q2)
          then wedgeSignPairs (k + 1) m1 ((a2 % 4) + 4 * q2) * c1 * d2 else 0) =
        (if q % 4 = pairOr (m1 % 4) (a2 % 4) then pairWedgeSign (m1 % 4) (a2 % 4) else 0) *
          (if (popcountPairs k (m1 / 4) * pairPop (a2 % 4)) % 2 == 1 then (-1 : Int) else 1) *
          (if q / 4 = orPairs k (m1 / 4) q2 then wedgeSignPairs k (m1 / 4) q2 * c1 * d2 else 0) := by
      conv => lhs; rw [hm1Eq]
      have hStep := coeffOf_wedgeSingleTermK_step_term k q (m1 % 4) (m1 / 4) (a2 % 4) q2 ha1 ha2 c1 d2
      have hMod1 : ((m1 % 4) + 4 * (m1 / 4)) % 4 = m1 % 4 := mod_four_of_add_mul _ _ ha1
      have hDiv1 : ((m1 % 4) + 4 * (m1 / 4)) / 4 = m1 / 4 := div_four_of_add_mul _ _ ha1
      exact hStep
    rw [hHead, Int.mul_add]
    omega

private theorem coeffOf_icScaledDerivMask_leibniz :
    ∀ (pols : List Int) (q m1 m2 : Nat) (c1 c2 : Int),
      coeffOf q (wedgeExtK pols.length (icScaledDerivMask pols m1 c1) (insertTerm m2 c2 [])) +
        coeffOf q (wedgeExtK pols.length (insertTerm m1 c1 []) (icScaledDerivMask pols m2 c2)) =
      coeffOf q (icScaledDerivMask pols (orPairs pols.length m1 m2)
        (wedgeSignPairs pols.length m1 m2 * c1 * c2))
  | [], q, m1, m2, c1, c2 => by
    simp [icScaledDerivMask, coeffOf_wedgeExtK_insert_left, wedgeSingleTermK, wedgeExtK, coeffOf]
  | s :: rest, q, m1, m2, c1, c2 => by
    let k := rest.length
    have ha1 : m1 % 4 < 4 := Nat.mod_lt m1 four_pos
    have ha2 : m2 % 4 < 4 := Nat.mod_lt m2 four_pos
    have hor : pairOr (m1 % 4) (m2 % 4) < 4 := pairOr_lt_four (m1 % 4) (m2 % 4) ha1 ha2
    have hm1Eq : m1 = (m1 % 4) + 4 * (m1 / 4) := by rw [Nat.add_comm, Nat.div_add_mod]
    have hm2Eq : m2 = (m2 % 4) + 4 * (m2 / 4) := by rw [Nat.add_comm, Nat.div_add_mod]
    let p1 := popcountPairs k (m1 / 4)
    let cr := if (p1 * pairPop (m2 % 4)) % 2 == 1 then (-1 : Int) else 1
    let wsUp := if q / 4 = orPairs k (m1 / 4) (m2 / 4)
                then wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2 else 0
    have hPop1 : AllPopcountPairsEq k p1 (icScaledDerivMask rest (m1 / 4) c1) :=
      allPopcountPairsEq_icScaledDerivMask rest (m1 / 4) c1
    have ih := coeffOf_icScaledDerivMask_leibniz rest (q / 4) (m1 / 4) (m2 / 4) c1 c2
    have hLeftLocal :
        coeffOf q (wedgeExtK (k + 1) (icScaledDerivMask (s :: rest) m1 c1) (insertTerm m2 c2 [])) =
          icLocalWedgeLeft s q m1 m2 * cr * wsUp +
          (if q % 4 = pairOr (m1 % 4) (m2 % 4) then pairWedgeSign (m1 % 4) (m2 % 4) else 0) * cr *
            coeffOf (q / 4) (wedgeExtK k (icScaledDerivMask rest (m1 / 4) c1)
              (insertTerm (m2 / 4) c2 [])) := by
      conv => lhs; arg 2; arg 2; unfold icScaledDerivMask
      try dsimp only
      have hUpL := coeffOf_wedgeExtK_prepend_left k q (m1 % 4) m2 p1 c2
        (icScaledDerivMask rest (m1 / 4) c1) hPop1 []
      rw [Nat.mod_mod] at hUpL
      have hZ : coeffOf q (wedgeExtK (k + 1) [] (insertTerm m2 c2 [])) = 0 := rfl
      rw [hZ, Int.add_zero] at hUpL
      have hLocTerm : ∀ (r1 : Nat) (hr1 : r1 < 4) (d1 : Int),
          coeffOf q (wedgeSingleTermK (k + 1) (r1 + 4 * (m1 / 4)) d1 (insertTerm m2 c2 [])) =
            d1 * (if q % 4 = pairOr r1 (m2 % 4) then pairWedgeSign r1 (m2 % 4) else 0) * cr *
              (if q / 4 = orPairs k (m1 / 4) (m2 / 4) then wedgeSignPairs k (m1 / 4) (m2 / 4) * c2 else 0) := by
        intro r1 hr1 d1
        rw [coeffOf_wedgeSingleTermK_insert_right]
        have hZ' : coeffOf q (wedgeSingleTermK (k + 1) (r1 + 4 * (m1 / 4)) d1 []) = 0 := rfl
        rw [hZ', Int.add_zero]
        conv => lhs; rw [hm2Eq]
        rw [coeffOf_wedgeSingleTermK_step_term k q r1 (m1 / 4) (m2 % 4) (m2 / 4) hr1 ha2 d1 c2]
        unfold cr p1
        if hd : q / 4 = orPairs k (m1 / 4) (m2 / 4) then
          simp only [hd, ite_true]; ac_rfl
        else
          simp [hd]
      unfold icLocalWedgeLeft
      revert ha1 hUpL
      generalize m1 % 4 = rm1
      intro ha1 hUpL
      match rm1 with
      | 0 | 3 =>
        simp [hUpL, cr]
      | 1 =>
        simp only [coeffOf_wedgeExtK_insert_left, hUpL,
          hLocTerm 1 (by decide) (s * c1), hLocTerm 2 (by decide) (2 * s * c1)]
        unfold wsUp cr
        if hd : q / 4 = orPairs k (m1 / 4) (m2 / 4) then
          simp only [hd, ite_true, Int.add_mul]
          have e1 : s * c1 * (if q % 4 = pairOr 1 (m2 % 4) then pairWedgeSign 1 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c2) =
              s * (if q % 4 = pairOr 1 (m2 % 4) then pairWedgeSign 1 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          have e2 : 2 * s * c1 * (if q % 4 = pairOr 2 (m2 % 4) then pairWedgeSign 2 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c2) =
              2 * s * (if q % 4 = pairOr 2 (m2 % 4) then pairWedgeSign 2 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          rw [e1, e2]; omega
        else
          simp [hd]
      | 2 =>
        simp only [coeffOf_wedgeExtK_insert_left, hUpL,
          hLocTerm 1 (by decide) (-2 * s * c1), hLocTerm 2 (by decide) (-s * c1)]
        unfold wsUp cr
        if hd : q / 4 = orPairs k (m1 / 4) (m2 / 4) then
          simp only [hd, ite_true, Int.add_mul]
          have e1 : (-2 * s * c1) * (if q % 4 = pairOr 1 (m2 % 4) then pairWedgeSign 1 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c2) =
              (-2 * s) * (if q % 4 = pairOr 1 (m2 % 4) then pairWedgeSign 1 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          have e2 : (-s * c1) * (if q % 4 = pairOr 2 (m2 % 4) then pairWedgeSign 2 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c2) =
              (-s) * (if q % 4 = pairOr 2 (m2 % 4) then pairWedgeSign 2 (m2 % 4) else 0) *
              (if (p1 * pairPop (m2 % 4)) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          rw [e1, e2]; omega
        else
          simp [hd]
      | n + 4 => exact False.elim (not_lt_four_of_add_four n ha1)
    have hRightLocal :
        coeffOf q (wedgeExtK (k + 1) (insertTerm m1 c1 []) (icScaledDerivMask (s :: rest) m2 c2)) =
          icLocalWedgeRight s q m1 m2 * cr * wsUp +
          (if q % 4 = pairOr (m1 % 4) (m2 % 4) then pairWedgeSign (m1 % 4) (m2 % 4) else 0) * cr *
            coeffOf (q / 4) (wedgeExtK k (insertTerm (m1 / 4) c1 [])
              (icScaledDerivMask rest (m2 / 4) c2)) := by
      rw [coeffOf_wedgeExtK_insert_left]
      have hZ0 : coeffOf q (wedgeExtK (k + 1) [] (icScaledDerivMask (s :: rest) m2 c2)) = 0 := rfl
      rw [hZ0, Int.add_zero]
      have hSub1 : coeffOf (q / 4) (wedgeExtK k (insertTerm (m1 / 4) c1 [])
          (icScaledDerivMask rest (m2 / 4) c2)) =
          coeffOf (q / 4) (wedgeSingleTermK k (m1 / 4) c1 (icScaledDerivMask rest (m2 / 4) c2)) := by
        rw [coeffOf_wedgeExtK_insert_left]; simp [wedgeExtK, coeffOf]
      rw [hSub1]
      conv => lhs; arg 2; unfold icScaledDerivMask
      try dsimp only
      have hUpR := coeffOf_wedgeSingleTermK_prepend_right k q m1 (m2 % 4) c1
        (icScaledDerivMask rest (m2 / 4) c2) []
      rw [Nat.mod_mod] at hUpR
      have hZ1 : coeffOf q (wedgeSingleTermK (k + 1) m1 c1 []) = 0 := rfl
      rw [hZ1, Int.add_zero] at hUpR
      have hLocR : ∀ (r2 : Nat) (hr2 : r2 < 4) (hp2 : pairPop r2 = pairPop (m2 % 4)) (d2 : Int),
          (if q = orPairs (k + 1) m1 (r2 + 4 * (m2 / 4))
            then wedgeSignPairs (k + 1) m1 (r2 + 4 * (m2 / 4)) * c1 * d2 else 0) =
          d2 * (if q % 4 = pairOr (m1 % 4) r2 then pairWedgeSign (m1 % 4) r2 else 0) * cr *
            (if q / 4 = orPairs k (m1 / 4) (m2 / 4) then wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 else 0) := by
        intro r2 hr2 hp2 d2
        conv => lhs; rw [hm1Eq]
        rw [coeffOf_wedgeSingleTermK_step_term k q (m1 % 4) (m1 / 4) r2 (m2 / 4) ha1 hr2 c1 d2, hp2]
        unfold cr p1
        if hd : q / 4 = orPairs k (m1 / 4) (m2 / 4) then
          simp only [hd, ite_true]; ac_rfl
        else
          simp [hd]
      unfold cr at hLocR ⊢
      unfold icLocalWedgeRight
      revert ha2 hUpR hLocR
      generalize m2 % 4 = rm2
      intro ha2 hUpR hLocR
      match rm2 with
      | 0 | 3 =>
        simp [hUpR, p1, pairPop]
      | 1 =>
        try dsimp only
        simp only [coeffOf_wedgeSingleTermK_insert_right, hUpR,
          hLocR 1 (by decide) rfl (s * c2), hLocR 2 (by decide) rfl (2 * s * c2)]
        unfold wsUp p1
        if hd : q / 4 = orPairs k (m1 / 4) (m2 / 4) then
          simp only [hd, ite_true, Int.add_mul, pairPop]
          have e1 : s * c2 * (if q % 4 = pairOr (m1 % 4) 1 then pairWedgeSign (m1 % 4) 1 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1) =
              s * (if q % 4 = pairOr (m1 % 4) 1 then pairWedgeSign (m1 % 4) 1 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          have e2 : 2 * s * c2 * (if q % 4 = pairOr (m1 % 4) 2 then pairWedgeSign (m1 % 4) 2 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1) =
              2 * s * (if q % 4 = pairOr (m1 % 4) 2 then pairWedgeSign (m1 % 4) 2 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          rw [e1, e2]; omega
        else
          simp [hd]
      | 2 =>
        try dsimp only
        simp only [coeffOf_wedgeSingleTermK_insert_right, hUpR,
          hLocR 1 (by decide) rfl (-2 * s * c2), hLocR 2 (by decide) rfl (-s * c2)]
        unfold wsUp p1
        if hd : q / 4 = orPairs k (m1 / 4) (m2 / 4) then
          simp only [hd, ite_true, Int.add_mul, pairPop]
          have e1 : (-2 * s * c2) * (if q % 4 = pairOr (m1 % 4) 1 then pairWedgeSign (m1 % 4) 1 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1) =
              (-2 * s) * (if q % 4 = pairOr (m1 % 4) 1 then pairWedgeSign (m1 % 4) 1 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          have e2 : (-s * c2) * (if q % 4 = pairOr (m1 % 4) 2 then pairWedgeSign (m1 % 4) 2 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1) =
              (-s) * (if q % 4 = pairOr (m1 % 4) 2 then pairWedgeSign (m1 % 4) 2 else 0) *
              (if (popcountPairs k (m1 / 4) * 1) % 2 == 1 then -1 else 1) *
              (wedgeSignPairs k (m1 / 4) (m2 / 4) * c1 * c2) := by ac_rfl
          rw [e1, e2]; omega
        else
          simp [hd]
      | n + 4 => exact False.elim (not_lt_four_of_add_four n ha2)
    change coeffOf q (wedgeExtK (k + 1) (icScaledDerivMask (s :: rest) m1 c1) (insertTerm m2 c2 [])) +
        coeffOf q (wedgeExtK (k + 1) (insertTerm m1 c1 []) (icScaledDerivMask (s :: rest) m2 c2)) =
      coeffOf q (icScaledDerivMask (s :: rest) (orPairs (k + 1) m1 m2)
        (wedgeSignPairs (k + 1) m1 m2 * c1 * c2))
    rw [hLeftLocal, hRightLocal]
    have hComb :
        (icLocalWedgeLeft s q m1 m2 * cr * wsUp +
          (if q % 4 = pairOr (m1 % 4) (m2 % 4) then pairWedgeSign (m1 % 4) (m2 % 4) else 0) * cr *
            coeffOf (q / 4) (wedgeExtK k (icScaledDerivMask rest (m1 / 4) c1)
              (insertTerm (m2 / 4) c2 []))) +
        (icLocalWedgeRight s q m1 m2 * cr * wsUp +
          (if q % 4 = pairOr (m1 % 4) (m2 % 4) then pairWedgeSign (m1 % 4) (m2 % 4) else 0) * cr *
            coeffOf (q / 4) (wedgeExtK k (insertTerm (m1 / 4) c1 [])
              (icScaledDerivMask rest (m2 / 4) c2))) =
        (icLocalWedgeLeft s q m1 m2 + icLocalWedgeRight s q m1 m2) * cr * wsUp +
          (if q % 4 = pairOr (m1 % 4) (m2 % 4) then pairWedgeSign (m1 % 4) (m2 % 4) else 0) * cr *
            (coeffOf (q / 4) (wedgeExtK k (icScaledDerivMask rest (m1 / 4) c1)
              (insertTerm (m2 / 4) c2 [])) +
             coeffOf (q / 4) (wedgeExtK k (insertTerm (m1 / 4) c1 [])
              (icScaledDerivMask rest (m2 / 4) c2))) := by
      simp only [Int.add_mul, Int.mul_add]
      omega
    rw [hComb, icLocalWedge_leibniz_pair, ih, coeffOf_icScaledDerivMask, coeffOf_icScaledDerivMask]
    simp only [icDerivMatPairs, orPairs, wedgeSignPairs,
      mod_four_of_add_mul (pairOr (m1 % 4) (m2 % 4)) (orPairs k (m1 / 4) (m2 / 4)) hor,
      div_four_of_add_mul (pairOr (m1 % 4) (m2 % 4)) (orPairs k (m1 / 4) (m2 / 4)) hor]
    unfold wsUp cr p1
    try dsimp only [k]
    if hd : q / 4 = orPairs rest.length (m1 / 4) (m2 / 4) then
      simp only [hd, ite_true, Int.add_mul]
      if hm : q % 4 = pairOr (m1 % 4) (m2 % 4) then
        simp only [hm, ite_true]; ac_rfl
      else
        simp only [hm, ite_false, Int.zero_mul, Int.add_zero]; ac_rfl
    else
      simp only [hd, ite_false, Int.mul_zero, Int.zero_add]
      if hm : q % 4 = pairOr (m1 % 4) (m2 % 4) then
        simp only [hm, ite_true]; ac_rfl
      else
        simp [hm]

private theorem icScaledDeriv_wedgeExt (pols : List Int) (hLen : pols.length = 6)
    (u v : ExtForm) :
    icScaledDeriv pols (wedgeExt u v) =
      addExt (wedgeExt (icScaledDeriv pols u) v) (wedgeExt u (icScaledDeriv pols v)) := by
  apply canonicalExt_ext (canonicalExt_icScaledDeriv pols (wedgeExt u v))
    (canonicalExt_addExt (wedgeExt (icScaledDeriv pols u) v)
      (canonicalExt_wedgeExt u (icScaledDeriv pols v)))
  intro q
  rw [coeffOf_addExt, ← wedgeExtK_six (icScaledDeriv pols u) v,
    ← wedgeExtK_six u (icScaledDeriv pols v)]
  induction u with
  | nil => simp [icScaledDeriv, wedgeExt, wedgeExtK, coeffOf]
  | cons hd r1 ih1 =>
    rcases hd with ⟨m1, c1⟩
    simp only [wedgeExt, icScaledDeriv, coeffOf_icScaledDeriv_addExt,
      coeffOf_wedgeExtK_add_left, ih1]
    have hSingle : coeffOf q (icScaledDeriv pols (wedgeSingleTerm m1 c1 v)) =
        coeffOf q (wedgeExtK 6 (icScaledDerivMask pols m1 c1) v) +
          coeffOf q (wedgeSingleTermK 6 m1 c1 (icScaledDeriv pols v)) := by
      clear ih1
      induction v with
      | nil =>
        have hR0 : ∀ w : ExtForm, coeffOf q (wedgeExtK 6 w []) = 0 := by
          intro w; induction w with
          | nil => rfl
          | cons _ rw ihw => simp [wedgeExtK, coeffOf_addExt, wedgeSingleTermK, coeffOf, ihw]
        simp [wedgeSingleTerm, icScaledDeriv, wedgeSingleTermK, coeffOf, hR0]
      | cons hd2 r2 ih2 =>
        rcases hd2 with ⟨m2, c2⟩
        have hSplitR : ∀ w : ExtForm,
            coeffOf q (wedgeExtK 6 w ((m2, c2) :: r2)) =
              coeffOf q (wedgeExtK 6 w (insertTerm m2 c2 [])) + coeffOf q (wedgeExtK 6 w r2) := by
          intro w; induction w with
          | nil => simp [wedgeExtK, coeffOf]
          | cons hw rw ihw =>
            rcases hw with ⟨mw, cw⟩
            simp only [wedgeExtK, coeffOf_addExt, ihw,
              coeffOf_wedgeSingleTermK_insert_right, wedgeSingleTermK, coeffOf_insertTerm, coeffOf]
            omega
        have hSplitL : coeffOf q (wedgeExtK 6 (insertTerm m1 c1 []) (icScaledDerivMask pols m2 c2)) =
            coeffOf q (wedgeSingleTermK 6 m1 c1 (icScaledDerivMask pols m2 c2)) := by
          rw [coeffOf_wedgeExtK_insert_left]; simp [wedgeExtK, coeffOf]
        have hLeib := coeffOf_icScaledDerivMask_leibniz pols q m1 m2 c1 c2
        rw [hLen] at hLeib
        simp only [wedgeSingleTerm, coeffOf_icScaledDeriv_insertTerm,
          icScaledDeriv, coeffOf_wedgeSingleTermK_add_right, ih2, hSplitR, ← hSplitL,
          ← coeffOf_icScaledDerivMask, orMasks12, wedgeSignMasks12]
        omega
    simp only [wedgeExtK, coeffOf_addExt]
    rw [hSingle]
    omega

private theorem icScaledDeriv_wedge_zero (pols : List Int) (hLen : pols.length = 6)
    {u v : ExtForm} (hu : icScaledDeriv pols u = []) (hv : icScaledDeriv pols v = []) :
    icScaledDeriv pols (wedgeExt u v) = [] := by
  rw [icScaledDeriv_wedgeExt pols hLen u v, hu, hv]
  have hRightEmpty : ∀ w : ExtForm, wedgeExt w [] = [] := by
    intro w; induction w with
    | nil => rfl
    | cons _ rw ih => simp [wedgeExt, wedgeSingleTerm, addExt, ih]
  rw [hRightEmpty u]
  rfl

-- ============================================================================
-- Rank-18 Saturated `NS_{Q(ζ_3)}` Integral Basis Proofs
-- ============================================================================

private theorem nsEisensteinBasis_props (r : Nat) (hr : r < 18) :
    icScaledDeriv33 (nsEisensteinBasis r) = [] ∧
    T2 (nsEisensteinBasis r) = nsEisensteinBasis r ∧
    iotaPlusExt (nsEisensteinBasis r) = nsEisensteinBasis r := by
  match r with
  | 0  => exact ⟨rfl, rfl, rfl⟩ | 1  => exact ⟨rfl, rfl, rfl⟩ | 2  => exact ⟨rfl, rfl, rfl⟩
  | 3  => exact ⟨rfl, rfl, rfl⟩ | 4  => exact ⟨rfl, rfl, rfl⟩ | 5  => exact ⟨rfl, rfl, rfl⟩
  | 6  => exact ⟨rfl, rfl, rfl⟩ | 7  => exact ⟨rfl, rfl, rfl⟩ | 8  => exact ⟨rfl, rfl, rfl⟩
  | 9  => exact ⟨rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, rfl, rfl⟩
  | 12 => exact ⟨rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, rfl, rfl⟩
  | 15 => exact ⟨rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, rfl, rfl⟩
  | n + 18 =>
    exfalso
    have h1 := Nat.lt_of_succ_lt_succ hr
    have h2 := Nat.lt_of_succ_lt_succ h1
    have h3 := Nat.lt_of_succ_lt_succ h2
    have h4 := Nat.lt_of_succ_lt_succ h3
    have h5 := Nat.lt_of_succ_lt_succ h4
    have h6 := Nat.lt_of_succ_lt_succ h5
    have h7 := Nat.lt_of_succ_lt_succ h6
    have h8 := Nat.lt_of_succ_lt_succ h7
    have h9 := Nat.lt_of_succ_lt_succ h8
    have h10 := Nat.lt_of_succ_lt_succ h9
    have h11 := Nat.lt_of_succ_lt_succ h10
    have h12 := Nat.lt_of_succ_lt_succ h11
    have h13 := Nat.lt_of_succ_lt_succ h12
    have h14 := Nat.lt_of_succ_lt_succ h13
    exact not_lt_four_of_add_four n h14

private theorem canonicalExt_evalNSEisensteinBasis18 (coeffs : Fin 18 → Int) :
    CanonicalExt (evalNSEisensteinBasis18 coeffs) := by
  unfold evalNSEisensteinBasis18
  repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt)

private theorem coeffOf_evalNSEisensteinBasis18 (coeffs : Fin 18 → Int) (q : Nat) :
    coeffOf q (evalNSEisensteinBasis18 coeffs) =
      coeffs ⟨0, by decide⟩ * coeffOf q (nsEisensteinBasis 0) +
      coeffs ⟨1, by decide⟩ * coeffOf q (nsEisensteinBasis 1) +
      coeffs ⟨2, by decide⟩ * coeffOf q (nsEisensteinBasis 2) +
      coeffs ⟨3, by decide⟩ * coeffOf q (nsEisensteinBasis 3) +
      coeffs ⟨4, by decide⟩ * coeffOf q (nsEisensteinBasis 4) +
      coeffs ⟨5, by decide⟩ * coeffOf q (nsEisensteinBasis 5) +
      coeffs ⟨6, by decide⟩ * coeffOf q (nsEisensteinBasis 6) +
      coeffs ⟨7, by decide⟩ * coeffOf q (nsEisensteinBasis 7) +
      coeffs ⟨8, by decide⟩ * coeffOf q (nsEisensteinBasis 8) +
      coeffs ⟨9, by decide⟩ * coeffOf q (nsEisensteinBasis 9) +
      coeffs ⟨10, by decide⟩ * coeffOf q (nsEisensteinBasis 10) +
      coeffs ⟨11, by decide⟩ * coeffOf q (nsEisensteinBasis 11) +
      coeffs ⟨12, by decide⟩ * coeffOf q (nsEisensteinBasis 12) +
      coeffs ⟨13, by decide⟩ * coeffOf q (nsEisensteinBasis 13) +
      coeffs ⟨14, by decide⟩ * coeffOf q (nsEisensteinBasis 14) +
      coeffs ⟨15, by decide⟩ * coeffOf q (nsEisensteinBasis 15) +
      coeffs ⟨16, by decide⟩ * coeffOf q (nsEisensteinBasis 16) +
      coeffs ⟨17, by decide⟩ * coeffOf q (nsEisensteinBasis 17) := by
  unfold evalNSEisensteinBasis18
  simp only [coeffOf_addExt, coeffOf_scaleExt]
  omega

private theorem coeffOf_nsEisensteinBasis_closed (m : Nat) :
    coeffOf m (nsEisensteinBasis 0) = (if m = 3 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 1) = (if m = 12 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 2) = (if m = 48 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 3) = (if m = 5 then 1 else 0) + (if m = 6 then 1 else 0) + (if m = 10 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 4) = (if m = 5 then 1 else 0) + (if m = 9 then 1 else 0) + (if m = 10 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 5) = (if m = 17 then 1 else 0) + (if m = 18 then 1 else 0) + (if m = 34 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 6) = (if m = 17 then 1 else 0) + (if m = 33 then 1 else 0) + (if m = 34 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 7) = (if m = 20 then 1 else 0) + (if m = 24 then 1 else 0) + (if m = 40 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 8) = (if m = 20 then 1 else 0) + (if m = 36 then 1 else 0) + (if m = 40 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 9) = (if m = 192 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 10) = (if m = 768 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 11) = (if m = 3072 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 12) = (if m = 320 then 1 else 0) + (if m = 384 then 1 else 0) + (if m = 640 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 13) = (if m = 320 then 1 else 0) + (if m = 576 then 1 else 0) + (if m = 640 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 14) = (if m = 1088 then 1 else 0) + (if m = 1152 then 1 else 0) + (if m = 2176 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 15) = (if m = 1088 then 1 else 0) + (if m = 2112 then 1 else 0) + (if m = 2176 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 16) = (if m = 1280 then 1 else 0) + (if m = 1536 then 1 else 0) + (if m = 2560 then 1 else 0) ∧
    coeffOf m (nsEisensteinBasis 17) = (if m = 1280 then 1 else 0) + (if m = 2304 then 1 else 0) + (if m = 2560 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [nsEisensteinBasis, basis1, wedgeExt, wedgeSingleTerm, addExt, insertTerm,
      coeffOf, orMasks12, orPairs, pairOr, wedgeSignMasks12, wedgeSignPairs, pairWedgeSign,
      popcountPairs, pairPop]; try omega)

private theorem evalNSEisensteinBasis18_pivot_coeff (coeffs : Fin 18 → Int) (r : Fin 18) :
    coeffOf (nsEisensteinPivotMask r.val) (evalNSEisensteinBasis18 coeffs) = coeffs r := by
  have hr := r.isLt
  rw [coeffOf_evalNSEisensteinBasis18]
  rcases coeffOf_nsEisensteinBasis_closed (nsEisensteinPivotMask r.val) with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  have hCases :
      r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩ ∨
      r = ⟨3, by decide⟩ ∨ r = ⟨4, by decide⟩ ∨ r = ⟨5, by decide⟩ ∨
      r = ⟨6, by decide⟩ ∨ r = ⟨7, by decide⟩ ∨ r = ⟨8, by decide⟩ ∨
      r = ⟨9, by decide⟩ ∨ r = ⟨10, by decide⟩ ∨ r = ⟨11, by decide⟩ ∨
      r = ⟨12, by decide⟩ ∨ r = ⟨13, by decide⟩ ∨ r = ⟨14, by decide⟩ ∨
      r = ⟨15, by decide⟩ ∨ r = ⟨16, by decide⟩ ∨ r = ⟨17, by decide⟩ := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.mk.injEq]
    omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [nsEisensteinPivotMask]; omega)

private theorem evalNSEisensteinBasis18_lin_indep (coeffs : Fin 18 → Int)
    (hZero : evalNSEisensteinBasis18 coeffs = []) (r : Fin 18) : coeffs r = 0 := by
  have h := evalNSEisensteinBasis18_pivot_coeff coeffs r
  rw [hZero] at h
  exact h.symm

private def isPlucker2Mask66 (q : Nat) : Bool :=
  q == 3 || q == 5 || q == 6 || q == 9 || q == 10 || q == 12 || q == 17 || q == 18 ||
  q == 20 || q == 24 || q == 33 || q == 34 || q == 36 || q == 40 || q == 48 ||
  q == 65 || q == 66 || q == 68 || q == 72 || q == 80 || q == 96 ||
  q == 129 || q == 130 || q == 132 || q == 136 || q == 144 || q == 160 || q == 192 ||
  q == 257 || q == 258 || q == 260 || q == 264 || q == 272 || q == 288 || q == 320 || q == 384 ||
  q == 513 || q == 514 || q == 516 || q == 520 || q == 528 || q == 544 || q == 576 || q == 640 || q == 768 ||
  q == 1025 || q == 1026 || q == 1028 || q == 1032 || q == 1040 || q == 1056 || q == 1088 || q == 1152 || q == 1280 || q == 1536 ||
  q == 2049 || q == 2050 || q == 2052 || q == 2056 || q == 2064 || q == 2080 || q == 2112 || q == 2176 || q == 2304 || q == 2560 || q == 3072

private def allPlucker2Match : Nat → Bool
  | 0 => true
  | q + 1 =>
    (if popcount12 q == 2 then isPlucker2Mask66 q else true) && allPlucker2Match q

set_option maxRecDepth 65536 in
private theorem allPlucker2Match_4096 : allPlucker2Match 4096 = true := rfl

private theorem allPlucker2Match_sound :
    ∀ (bound q : Nat), allPlucker2Match bound = true → q < bound → popcount12 q = 2 →
      isPlucker2Mask66 q = true
  | 0, _, _, hq, _ => False.elim (Nat.not_lt_zero _ hq)
  | b + 1, q, hAll, hq, hp => by
    unfold allPlucker2Match at hAll
    cases hCheck : (if popcount12 b == 2 then isPlucker2Mask66 b else true)
    · rw [hCheck] at hAll
      exact Bool.noConfusion hAll
    · rw [hCheck, Bool.true_and] at hAll
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with
      | inl hLt => exact allPlucker2Match_sound b q hAll hLt hp
      | inr hEq =>
        subst hEq
        have hpBeq : (popcount12 q == 2) = true := beq_iff_eq.mpr hp
        rw [hpBeq] at hCheck
        exact hCheck

private theorem isPlucker2Mask66_of_lt4096 (q : Nat) (hq : q < 4096) (hp : popcount12 q = 2) :
    isPlucker2Mask66 q = true :=
  allPlucker2Match_sound 4096 q allPlucker2Match_4096 hq hp

private theorem coeffOf_zero_of_not_plucker2 {d : ExtForm}
    (hMem : ∀ m c, (m, c) ∈ d → m < 4096 ∧ popcount12 m = 2)
    {q : Nat} (hNot : isPlucker2Mask66 q = false) :
    coeffOf q d = 0 := by
  induction d with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    have hm := hMem m c (List.Mem.head rest)
    have hmTrue := isPlucker2Mask66_of_lt4096 m hm.1 hm.2
    have hqNe : q ≠ m := by
      intro hEq
      rw [hEq, hmTrue] at hNot
      exact Bool.noConfusion hNot
    have hTail := ih (fun m' c' h => hMem m' c' (List.Mem.tail _ h))
    simp [coeffOf, hqNe, hTail]

private theorem ne_of_isPlucker2Mask66_false {q m0 : Nat}
    (hNot : isPlucker2Mask66 q = false) (hm0 : isPlucker2Mask66 m0 = true) : q ≠ m0 := by
  intro hEq
  rw [hEq, hm0] at hNot
  exact Bool.noConfusion hNot

private theorem coeffOf_evalNSEisenstein_zero_of_not_plucker2 (coeffs : Fin 18 → Int)
    {q : Nat} (hNot : isPlucker2Mask66 q = false) :
    coeffOf q (evalNSEisensteinBasis18 coeffs) = 0 := by
  rw [coeffOf_evalNSEisensteinBasis18]
  rcases coeffOf_nsEisensteinBasis_closed q with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  have n3 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 3 = true)
  have n5 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 5 = true)
  have n6 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 6 = true)
  have n9 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 9 = true)
  have n10 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 10 = true)
  have n12 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 12 = true)
  have n17 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 17 = true)
  have n18 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 18 = true)
  have n20 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 20 = true)
  have n24 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 24 = true)
  have n33 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 33 = true)
  have n34 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 34 = true)
  have n36 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 36 = true)
  have n40 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 40 = true)
  have n48 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 48 = true)
  have n192 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 192 = true)
  have n320 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 320 = true)
  have n384 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 384 = true)
  have n576 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 576 = true)
  have n640 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 640 = true)
  have n768 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 768 = true)
  have n1088 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 1088 = true)
  have n1152 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 1152 = true)
  have n1280 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 1280 = true)
  have n1536 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 1536 = true)
  have n2112 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 2112 = true)
  have n2176 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 2176 = true)
  have n2304 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 2304 = true)
  have n2560 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 2560 = true)
  have n3072 := ne_of_isPlucker2Mask66_false hNot (by rfl : isPlucker2Mask66 3072 = true)
  simp only [n3, n5, n6, n9, n10, n12, n17, n18, n20, n24, n33, n34, n36, n40, n48,
    n192, n320, n384, n576, n640, n768, n1088, n1152, n1280, n1536, n2112, n2176, n2304,
    n2560, n3072, ite_false, Int.add_zero, Int.mul_zero]

-- Exact adjoint list formulas for `coeffOf q (T2 d)` and `coeffOf q (icScaledDeriv33 d)`
-- on concrete 2-masks `q` so blockwise `4 × 4` integer linear equations extract in `O(1)`!
private def evalMaskComb (d : ExtForm) : List (Nat × Int) → Int
  | [] => 0
  | (m, s) :: rest => s * coeffOf m d + evalMaskComb d rest

private def jAdjStep (r : Nat) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (qUp, sUp) :: rest =>
    let base := 4 * qUp
    let tail := jAdjStep r rest
    match r % 4 with
    | 0 => (base, sUp) :: tail
    | 1 => (2 + base, -sUp) :: tail
    | 2 => (1 + base, sUp) :: (2 + base, -sUp) :: tail
    | _ => (3 + base, sUp) :: tail

private def jAdjMasks : Nat → Nat → List (Nat × Int)
  | 0, q => [(q, 1)]
  | k + 1, q => jAdjStep (q % 4) (jAdjMasks k (q / 4))

private theorem evalMaskComb_jAdjStep (r m : Nat) (c : Int) :
    ∀ items : List (Nat × Int),
      evalMaskComb (insertTerm m c []) (jAdjStep r items) =
        jMat2 (r % 4) (m % 4) * evalMaskComb (insertTerm (m / 4) c []) items
  | [] => by simp [jAdjStep, evalMaskComb]
  | (qUp, sUp) :: rest => by
    have hr : r % 4 < 4 := Nat.mod_lt r four_pos
    have hm : m % 4 < 4 := Nat.mod_lt m four_pos
    unfold jAdjStep
    try dsimp only
    have ih := evalMaskComb_jAdjStep r m c rest
    have hCoeffSingle : ∀ (r0 : Nat) (hr0 : r0 < 4),
        coeffOf (r0 + 4 * qUp) (insertTerm m c []) =
          (if m % 4 = r0 then 1 else 0) * coeffOf qUp (insertTerm (m / 4) c []) := by
      intro r0 hr0
      simp only [coeffOf_insertTerm, coeffOf, Int.add_zero]
      have hEqIff := eq_add_mul_four_iff m r0 qUp hr0
      if hEq : r0 + 4 * qUp = m then
        have hmd := hEqIff.mp hEq.symm
        rw [hEq, hmd.1, hmd.2]
        simp
      else
        have hNeSym : ¬ (m = r0 + 4 * qUp) := fun h => hEq h.symm
        simp only [hEq, ↓reduceIte]
        if hmr : m % 4 = r0 then
          have hd : ¬ (qUp = m / 4) := fun h => hNeSym (hEqIff.mpr ⟨hmr, h.symm⟩)
          simp [hmr, hd]
        else
          simp [hmr]
    have h0eq : 4 * qUp = 0 + 4 * qUp := (Nat.zero_add _).symm
    revert hr ih
    generalize r % 4 = rr
    intro hr ih
    match rr with
    | 0 =>
      simp only [evalMaskComb, ih, jMat2]
      rw [h0eq, hCoeffSingle 0 (by decide)]
      revert hm; generalize m % 4 = rm; intro hm
      match rm with
      | 0 | 1 | 2 | 3 => simp [Int.mul_add]; try ac_rfl
      | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)
    | 1 =>
      try dsimp only
      simp only [evalMaskComb, hCoeffSingle 2 (by decide), ih, jMat2]
      revert hm; generalize m % 4 = rm; intro hm
      match rm with
      | 0 | 1 | 3 => simp
      | 2 => simp [Int.mul_add, Int.neg_mul]; try omega
      | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)
    | 2 =>
      try dsimp only
      simp only [evalMaskComb, hCoeffSingle 1 (by decide), hCoeffSingle 2 (by decide), ih, jMat2]
      revert hm; generalize m % 4 = rm; intro hm
      match rm with
      | 0 | 3 => simp
      | 1 => simp [Int.mul_add]; try omega
      | 2 => simp [Int.mul_add, Int.neg_mul]; try omega
      | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)
    | 3 =>
      try dsimp only
      simp only [evalMaskComb, hCoeffSingle 3 (by decide), ih, jMat2]
      revert hm; generalize m % 4 = rm; intro hm
      match rm with
      | 0 | 1 | 2 | 3 => simp [Int.mul_add]; try ac_rfl
      | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n hr)

private theorem evalMaskComb_jAdjMasks :
    ∀ (k q m : Nat) (c : Int),
      evalMaskComb (insertTerm m c []) (jAdjMasks k q) = jMatPairs k q m * c
  | 0, q, m, c => by
    simp only [jAdjMasks, evalMaskComb, coeffOf_insertTerm, coeffOf, jMatPairs]
    split <;> omega
  | k + 1, q, m, c => by
    simp only [jAdjMasks, evalMaskComb_jAdjStep, Nat.mod_mod,
      evalMaskComb_jAdjMasks k (q / 4) (m / 4) c, jMatPairs]
    ac_rfl

private theorem evalMaskComb_insertTerm (m : Nat) (c : Int) (u : ExtForm) :
    ∀ items : List (Nat × Int),
      evalMaskComb (insertTerm m c u) items =
        evalMaskComb (insertTerm m c []) items + evalMaskComb u items
  | [] => rfl
  | (q0, s0) :: rest => by
    simp only [evalMaskComb, coeffOf_insertTerm, coeffOf,
      evalMaskComb_insertTerm m c u rest, Int.mul_add]
    omega

private theorem coeffOf_T2_eq_jAdj (q : Nat) :
    ∀ d : ExtForm, coeffOf q (T2 d) = evalMaskComb d (jAdjMasks 6 q)
  | [] => by
    have hEmpty : ∀ items : List (Nat × Int), evalMaskComb [] items = 0 := by
      intro items; induction items with
      | nil => rfl
      | cons hd rest ih => rcases hd with ⟨_, _⟩; simp [evalMaskComb, coeffOf, ih]
    simp [T2, liftJExt, coeffOf, hEmpty]
  | (m, c) :: rest => by
    have hCons : evalMaskComb ((m, c) :: rest) (jAdjMasks 6 q) =
        evalMaskComb (insertTerm m c []) (jAdjMasks 6 q) + evalMaskComb rest (jAdjMasks 6 q) := by
      induction (jAdjMasks 6 q) with
      | nil => rfl
      | cons hd ri ih =>
        rcases hd with ⟨q0, s0⟩
        simp only [evalMaskComb, coeffOf_insertTerm, coeffOf, ih, Int.mul_add]
        omega
    simp only [T2, liftJExt, coeffOf_addExt, coeffOf_liftJMaskPairs, hCons,
      evalMaskComb_jAdjMasks, ← coeffOf_T2_eq_jAdj q rest]

private def icAdjMasks : List Int → Nat → List (Nat × Int)
  | [], _ => []
  | s :: rest, q =>
    let base := 4 * (q / 4)
    let upper := (icAdjMasks rest (q / 4)).map (fun (qUp, sUp) => ((q % 4) + 4 * qUp, sUp))
    match q % 4 with
    | 1 => (1 + base, s) :: (2 + base, -2 * s) :: upper
    | 2 => (1 + base, 2 * s) :: (2 + base, -s) :: upper
    | _ => upper

private theorem evalMaskComb_map_prepend (a m : Nat) (c : Int) :
    ∀ items : List (Nat × Int),
      evalMaskComb (insertTerm m c []) (items.map (fun (qUp, sUp) => ((a % 4) + 4 * qUp, sUp))) =
        (if a % 4 = m % 4 then 1 else 0) * evalMaskComb (insertTerm (m / 4) c []) items
  | [] => by simp [evalMaskComb]
  | (qUp, sUp) :: rest => by
    have ha : a % 4 < 4 := Nat.mod_lt a four_pos
    simp only [List.map, evalMaskComb, coeffOf_insertTerm, coeffOf, Int.add_zero,
      evalMaskComb_map_prepend a m c rest]
    have hEqIff := eq_add_mul_four_iff m (a % 4) qUp ha
    if hEq : (a % 4) + 4 * qUp = m then
      have hmd := hEqIff.mp hEq.symm
      rw [hEq, hmd.1, hmd.2]
      simp [Int.mul_add]
    else
      have hNeSym : ¬ (m = (a % 4) + 4 * qUp) := fun h => hEq h.symm
      simp only [hEq, ↓reduceIte, Int.mul_zero, Int.zero_add]
      if ham : a % 4 = m % 4 then
        have hd : ¬ (qUp = m / 4) := fun h => hNeSym (hEqIff.mpr ⟨ham.symm, h.symm⟩)
        simp [ham, hd]
      else
        simp [ham]

private theorem evalMaskComb_icAdjMasks :
    ∀ (pols : List Int) (q m : Nat) (c : Int),
      evalMaskComb (insertTerm m c []) (icAdjMasks pols q) = icDerivMatPairs pols q m * c
  | [], _, _, _ => by simp [icAdjMasks, icDerivMatPairs, evalMaskComb]
  | s :: rest, q, m, c => by
    have hq : q % 4 < 4 := Nat.mod_lt q four_pos
    have hm : m % 4 < 4 := Nat.mod_lt m four_pos
    unfold icAdjMasks icDerivMatPairs
    try dsimp only
    have hUp : evalMaskComb (insertTerm m c [])
        ((icAdjMasks rest (q / 4)).map (fun (qUp, sUp) => ((q % 4) + 4 * qUp, sUp))) =
        (if q % 4 = m % 4 then 1 else 0) * (icDerivMatPairs rest (q / 4) (m / 4) * c) := by
      have h := evalMaskComb_map_prepend q m c (icAdjMasks rest (q / 4))
      rw [evalMaskComb_icAdjMasks rest (q / 4) (m / 4) c] at h
      exact h
    have hLoc : ∀ (r0 : Nat) (hr0 : r0 < 4),
        coeffOf (r0 + 4 * (q / 4)) (insertTerm m c []) =
          (if m % 4 = r0 then 1 else 0) * (if q / 4 = m / 4 then 1 else 0) * c := by
      intro r0 hr0
      simp only [coeffOf_insertTerm, coeffOf, Int.add_zero]
      have hEqIff := eq_add_mul_four_iff m r0 (q / 4) hr0
      if hEq : r0 + 4 * (q / 4) = m then
        have hmd := hEqIff.mp hEq.symm
        rw [hEq, hmd.1, hmd.2]
        simp
      else
        have hNeSym : ¬ (m = r0 + 4 * (q / 4)) := fun h => hEq h.symm
        simp only [hEq, ↓reduceIte]
        if hmr : m % 4 = r0 then
          have hd : ¬ (q / 4 = m / 4) := fun h => hNeSym (hEqIff.mpr ⟨hmr, h.symm⟩)
          simp [hmr, hd]
        else
          simp [hmr]
    try dsimp only at hUp
    revert hq hUp
    generalize q % 4 = rq
    intro hq hUp
    match rq with
    | 0 | 3 =>
      simp only []
      rw [hUp]
      simp [icDerivPair2, Int.mul_assoc]
    | 1 =>
      try dsimp only
      simp only [evalMaskComb, hLoc 1 (by decide), hLoc 2 (by decide), hUp, icDerivPair2]
      revert hm; generalize m % 4 = rm; intro hm
      match rm with
      | 0 | 3 => simp
      | 1 | 2 =>
        if hd : q / 4 = m / 4 then
          simp [hd, Int.add_mul, Int.mul_assoc]; try omega
        else
          simp [hd]
      | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)
    | 2 =>
      try dsimp only
      simp only [evalMaskComb, hLoc 1 (by decide), hLoc 2 (by decide), hUp, icDerivPair2]
      revert hm; generalize m % 4 = rm; intro hm
      match rm with
      | 0 | 3 => simp
      | 1 | 2 =>
        if hd : q / 4 = m / 4 then
          simp [hd, Int.add_mul, Int.mul_assoc]; try omega
        else
          simp [hd]
      | n + 4 => exact False.elim (not_lt_four_of_add_four n hm)
    | n + 4 => exact False.elim (not_lt_four_of_add_four n hq)

private theorem coeffOf_icScaledDeriv33_eq_icAdj (q : Nat) :
    ∀ d : ExtForm, coeffOf q (icScaledDeriv33 d) = evalMaskComb d (icAdjMasks icPols33 q)
  | [] => by
    have hEmpty : ∀ items : List (Nat × Int), evalMaskComb [] items = 0 := by
      intro items; induction items with
      | nil => rfl
      | cons hd rest ih => rcases hd with ⟨_, _⟩; simp [evalMaskComb, coeffOf, ih]
    simp [icScaledDeriv33, icScaledDeriv, coeffOf, hEmpty]
  | (m, c) :: rest => by
    have hCons : evalMaskComb ((m, c) :: rest) (icAdjMasks icPols33 q) =
        evalMaskComb (insertTerm m c []) (icAdjMasks icPols33 q) +
          evalMaskComb rest (icAdjMasks icPols33 q) := by
      induction (icAdjMasks icPols33 q) with
      | nil => rfl
      | cons hd ri ih =>
        rcases hd with ⟨q0, s0⟩
        simp only [evalMaskComb, coeffOf_insertTerm, coeffOf, ih, Int.mul_add]
        omega
    simp only [icScaledDeriv33, icScaledDeriv, coeffOf_addExt, coeffOf_icScaledDerivMask, hCons,
      evalMaskComb_icAdjMasks, ← coeffOf_icScaledDeriv33_eq_icAdj q rest]

-- Same-block 4-mask lemma: if `(ee, fe, ef, ff)` are the 4 masks of a same-block pair,
-- `T2 d = d` at `ee` and `fe` gives `c_ee = c_fe + c_ef` and `c_ff = c_fe + c_ef`!
private theorem sameBlock_pair_eqs (d : ExtForm) (hT2 : T2 d = d)
    (ee fe ef ff : Nat)
    (hJ_ee : jAdjMasks 6 ee = [(ff, 1)])
    (hJ_fe : jAdjMasks 6 fe = [(ef, -1), (ff, 1)]) :
    coeffOf ee d = coeffOf fe d + coeffOf ef d ∧
    coeffOf ff d = coeffOf fe d + coeffOf ef d := by
  have t_ee : coeffOf ee (T2 d) = coeffOf ee d := congrArg (coeffOf ee) hT2
  have t_fe : coeffOf fe (T2 d) = coeffOf fe d := congrArg (coeffOf fe) hT2
  rw [coeffOf_T2_eq_jAdj ee d, hJ_ee] at t_ee
  rw [coeffOf_T2_eq_jAdj fe d, hJ_fe] at t_fe
  simp only [evalMaskComb] at t_ee t_fe
  refine ⟨by omega, by omega⟩

-- Cross-block 4-mask lemma: on `(b1 ∈ +, b2 ∈ -)`, `T2 d = d` and `icScaledDeriv33 d = []`
-- force all 4 coefficients `(ee, fe, ef, ff)` to be `0`!
private theorem crossBlock_pair_zero (d : ExtForm)
    (hIc : icScaledDeriv33 d = []) (hT2 : T2 d = d)
    (ee fe ef ff : Nat)
    (hJ_ee : jAdjMasks 6 ee = [(ff, 1)])
    (hJ_fe : jAdjMasks 6 fe = [(ef, -1), (ff, 1)])
    (hIc_ee : icAdjMasks icPols33 ee = [(ee, 1), (fe, -2), (ee, -1), (ef, 2)])
    (hIc_fe : icAdjMasks icPols33 fe = [(ee, 2), (fe, -1), (fe, -1), (ff, 2)]) :
    coeffOf ee d = 0 ∧ coeffOf fe d = 0 ∧ coeffOf ef d = 0 ∧ coeffOf ff d = 0 := by
  have t_ee : coeffOf ee (T2 d) = coeffOf ee d := congrArg (coeffOf ee) hT2
  have t_fe : coeffOf fe (T2 d) = coeffOf fe d := congrArg (coeffOf fe) hT2
  have i_ee : coeffOf ee (icScaledDeriv33 d) = 0 := by rw [hIc]; rfl
  have i_fe : coeffOf fe (icScaledDeriv33 d) = 0 := by rw [hIc]; rfl
  rw [coeffOf_T2_eq_jAdj ee d, hJ_ee] at t_ee
  rw [coeffOf_T2_eq_jAdj fe d, hJ_fe] at t_fe
  rw [coeffOf_icScaledDeriv33_eq_icAdj ee d, hIc_ee] at i_ee
  rw [coeffOf_icScaledDeriv33_eq_icAdj fe d, hIc_fe] at i_fe
  simp only [evalMaskComb] at t_ee t_fe i_ee i_fe
  refine ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem coeffOf_evalNSEisenstein_eq_on_plucker2 (d : ExtForm)
    (hIc : icScaledDeriv33 d = []) (hT2 : T2 d = d) (q : Nat)
    (hq : isPlucker2Mask66 q = true) :
    coeffOf q (evalNSEisensteinBasis18 (projectNSEisensteinCoords d)) = coeffOf q d := by
  -- 6 same-block pairs
  have sb01 := sameBlock_pair_eqs d hT2 5 6 9 10 rfl rfl
  have sb02 := sameBlock_pair_eqs d hT2 17 18 33 34 rfl rfl
  have sb12 := sameBlock_pair_eqs d hT2 20 24 36 40 rfl rfl
  have sb34 := sameBlock_pair_eqs d hT2 320 384 576 640 rfl rfl
  have sb35 := sameBlock_pair_eqs d hT2 1088 1152 2112 2176 rfl rfl
  have sb45 := sameBlock_pair_eqs d hT2 1280 1536 2304 2560 rfl rfl
  -- 9 cross-block pairs
  have cb03 := crossBlock_pair_zero d hIc hT2 65 66 129 130 rfl rfl rfl rfl
  have cb13 := crossBlock_pair_zero d hIc hT2 68 72 132 136 rfl rfl rfl rfl
  have cb23 := crossBlock_pair_zero d hIc hT2 80 96 144 160 rfl rfl rfl rfl
  have cb04 := crossBlock_pair_zero d hIc hT2 257 258 513 514 rfl rfl rfl rfl
  have cb14 := crossBlock_pair_zero d hIc hT2 260 264 516 520 rfl rfl rfl rfl
  have cb24 := crossBlock_pair_zero d hIc hT2 272 288 528 544 rfl rfl rfl rfl
  have cb05 := crossBlock_pair_zero d hIc hT2 1025 1026 2049 2050 rfl rfl rfl rfl
  have cb15 := crossBlock_pair_zero d hIc hT2 1028 1032 2052 2056 rfl rfl rfl rfl
  have cb25 := crossBlock_pair_zero d hIc hT2 1040 1056 2064 2080 rfl rfl rfl rfl
  rw [coeffOf_evalNSEisensteinBasis18]
  change
    coeffOf 3 d * coeffOf q (nsEisensteinBasis 0) +
    coeffOf 12 d * coeffOf q (nsEisensteinBasis 1) +
    coeffOf 48 d * coeffOf q (nsEisensteinBasis 2) +
    coeffOf 6 d * coeffOf q (nsEisensteinBasis 3) +
    coeffOf 9 d * coeffOf q (nsEisensteinBasis 4) +
    coeffOf 18 d * coeffOf q (nsEisensteinBasis 5) +
    coeffOf 33 d * coeffOf q (nsEisensteinBasis 6) +
    coeffOf 24 d * coeffOf q (nsEisensteinBasis 7) +
    coeffOf 36 d * coeffOf q (nsEisensteinBasis 8) +
    coeffOf 192 d * coeffOf q (nsEisensteinBasis 9) +
    coeffOf 768 d * coeffOf q (nsEisensteinBasis 10) +
    coeffOf 3072 d * coeffOf q (nsEisensteinBasis 11) +
    coeffOf 384 d * coeffOf q (nsEisensteinBasis 12) +
    coeffOf 576 d * coeffOf q (nsEisensteinBasis 13) +
    coeffOf 1152 d * coeffOf q (nsEisensteinBasis 14) +
    coeffOf 2112 d * coeffOf q (nsEisensteinBasis 15) +
    coeffOf 1536 d * coeffOf q (nsEisensteinBasis 16) +
    coeffOf 2304 d * coeffOf q (nsEisensteinBasis 17) = coeffOf q d
  rcases coeffOf_nsEisensteinBasis_closed q with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  simp only [isPlucker2Mask66, Bool.or_eq_true, beq_iff_eq] at hq
  repeat (rcases hq with hq | rfl)
  all_goals
    try subst hq
    dsimp
    omega

private theorem evalNSEisensteinBasis18_spans_pure2Form (d : ExtForm)
    (hPure : IsPureCanonical2Form12 d) (hIc : icScaledDeriv33 d = []) (hT2 : T2 d = d) :
    evalNSEisensteinBasis18 (projectNSEisensteinCoords d) = d := by
  have hCanD : CanonicalExt d := by
    rw [← hPure.1]
    exact canonicalExt_normalizeExt d
  apply canonicalExt_ext (canonicalExt_evalNSEisensteinBasis18 (projectNSEisensteinCoords d)) hCanD
  intro q
  cases hMask : isPlucker2Mask66 q
  · rw [coeffOf_zero_of_not_plucker2 hPure.2 hMask,
      coeffOf_evalNSEisenstein_zero_of_not_plucker2 (projectNSEisensteinCoords d) hMask]
  · exact coeffOf_evalNSEisenstein_eq_on_plucker2 d hIc hT2 q hMask

private theorem iotaPlusExt_nsBasis_fixed (coeffs : Fin 18 → Int) :
    iotaPlusExt (evalNSEisensteinBasis18 coeffs) = evalNSEisensteinBasis18 coeffs := by
  have f : ∀ (r : Nat) (hr : r < 18) (c : Int) {acc : ExtForm},
      CanonicalExt acc → iotaPlusExt acc = acc →
      CanonicalExt (addExt (scaleExt c (nsEisensteinBasis r)) acc) ∧
      iotaPlusExt (addExt (scaleExt c (nsEisensteinBasis r)) acc) =
        addExt (scaleExt c (nsEisensteinBasis r)) acc := by
    intro r hr c acc hCan hFix
    refine ⟨canonicalExt_addExt _ hCan, ?_⟩
    rw [iotaPlusExt_addExt_canonical _ hCan hFix, iotaPlusExt_scaleExt,
      (nsEisensteinBasis_props r hr).2.2]
  have h17 : CanonicalExt (scaleExt (coeffs ⟨17, by decide⟩) (nsEisensteinBasis 17)) ∧
      iotaPlusExt (scaleExt (coeffs ⟨17, by decide⟩) (nsEisensteinBasis 17)) =
        scaleExt (coeffs ⟨17, by decide⟩) (nsEisensteinBasis 17) := by
    refine ⟨canonicalExt_scaleExt _ _, ?_⟩
    rw [iotaPlusExt_scaleExt, (nsEisensteinBasis_props 17 (by decide)).2.2]
  have h16 := f 16 (by decide) (coeffs ⟨16, by decide⟩) h17.1 h17.2
  have h15 := f 15 (by decide) (coeffs ⟨15, by decide⟩) h16.1 h16.2
  have h14 := f 14 (by decide) (coeffs ⟨14, by decide⟩) h15.1 h15.2
  have h13 := f 13 (by decide) (coeffs ⟨13, by decide⟩) h14.1 h14.2
  have h12 := f 12 (by decide) (coeffs ⟨12, by decide⟩) h13.1 h13.2
  have h11 := f 11 (by decide) (coeffs ⟨11, by decide⟩) h12.1 h12.2
  have h10 := f 10 (by decide) (coeffs ⟨10, by decide⟩) h11.1 h11.2
  have h9  := f 9  (by decide) (coeffs ⟨9,  by decide⟩) h10.1 h10.2
  have h8  := f 8  (by decide) (coeffs ⟨8,  by decide⟩) h9.1  h9.2
  have h7  := f 7  (by decide) (coeffs ⟨7,  by decide⟩) h8.1  h8.2
  have h6  := f 6  (by decide) (coeffs ⟨6,  by decide⟩) h7.1  h7.2
  have h5  := f 5  (by decide) (coeffs ⟨5,  by decide⟩) h6.1  h6.2
  have h4  := f 4  (by decide) (coeffs ⟨4,  by decide⟩) h5.1  h5.2
  have h3  := f 3  (by decide) (coeffs ⟨3,  by decide⟩) h4.1  h4.2
  have h2  := f 2  (by decide) (coeffs ⟨2,  by decide⟩) h3.1  h3.2
  have h1  := f 1  (by decide) (coeffs ⟨1,  by decide⟩) h2.1  h2.2
  have h0  := f 0  (by decide) (coeffs ⟨0,  by decide⟩) h1.1  h1.2
  exact h0.2

-- ============================================================================
-- Universal Holomorphicity of All `3 × 3` Eisenstein Matrix Graphs `M ∈ M_3(Z[ω])`
-- ============================================================================

private def isBasis1Mask12 (m : Nat) : Bool :=
  m == 1 || m == 2 || m == 4 || m == 8 || m == 16 || m == 32 ||
  m == 64 || m == 128 || m == 256 || m == 512 || m == 1024 || m == 2048

private def AllMasks1Form : ExtForm → Prop
  | [] => True
  | (m, _) :: rest => isBasis1Mask12 m = true ∧ AllMasks1Form rest

private theorem allMasks1Form_insertTerm {m : Nat} (c : Int) (hm : isBasis1Mask12 m = true) :
    ∀ {u : ExtForm}, AllMasks1Form u → AllMasks1Form (insertTerm m c u)
  | [], _ => by
    unfold insertTerm
    split
    · trivial
    · exact ⟨hm, trivial⟩
  | (m0, c0) :: rest, ⟨h0, hTail⟩ => by
    unfold insertTerm
    split
    · split
      · exact ⟨h0, hTail⟩
      · exact ⟨hm, h0, hTail⟩
    · split
      · try dsimp only
        split
        · exact hTail
        · exact ⟨h0, hTail⟩
      · exact ⟨h0, allMasks1Form_insertTerm c hm hTail⟩

private theorem allMasks1Form_addExt :
    ∀ {u v : ExtForm}, AllMasks1Form u → AllMasks1Form v → AllMasks1Form (addExt u v)
  | [], _, _, hv => hv
  | (_, c) :: _, _, ⟨hm, hRest⟩, hv =>
    allMasks1Form_insertTerm c hm (allMasks1Form_addExt hRest hv)

private theorem allMasks1Form_scaleExt (s : Int) :
    ∀ {u : ExtForm}, AllMasks1Form u → AllMasks1Form (scaleExt s u)
  | [], _ => trivial
  | (_, c) :: _, ⟨hm, hRest⟩ =>
    allMasks1Form_insertTerm (s * c) hm (allMasks1Form_scaleExt s hRest)

private theorem basis1_masks_anticomm {m1 m2 : Nat}
    (h1 : isBasis1Mask12 m1 = true) (h2 : isBasis1Mask12 m2 = true) (q : Nat) :
    (if q = orMasks12 m1 m2 then wedgeSignMasks12 m1 m2 else 0) +
      (if q = orMasks12 m2 m1 then wedgeSignMasks12 m2 m1 else 0) = 0 := by
  simp only [isBasis1Mask12, Bool.or_eq_true, beq_iff_eq] at h1 h2
  have hOrComm : orMasks12 m1 m2 = orMasks12 m2 m1 := by
    repeat (rcases h1 with h1 | rfl)
    all_goals
      try subst h1
      repeat (rcases h2 with h2 | rfl)
      all_goals
        try subst h2
        rfl
  have hSgnAnti : wedgeSignMasks12 m1 m2 + wedgeSignMasks12 m2 m1 = 0 := by
    repeat (rcases h1 with h1 | rfl)
    all_goals
      try subst h1
      repeat (rcases h2 with h2 | rfl)
      all_goals
        try subst h2
        rfl
  rw [← hOrComm]
  split
  · exact hSgnAnti
  · rfl

private theorem coeffOf_wedgeExt_oneForms_anticomm (q : Nat) :
    ∀ {u v : ExtForm}, AllMasks1Form u → AllMasks1Form v →
      coeffOf q (wedgeExt u v) + coeffOf q (wedgeExt v u) = 0
  | [], v, _, _ => by
    have hR0 : ∀ w : ExtForm, coeffOf q (wedgeExt w []) = 0 := by
      intro w; induction w with
      | nil => rfl
      | cons hd rw ih =>
        rcases hd with ⟨mw, cw⟩
        have hSingle0 : coeffOf q (wedgeSingleTerm mw cw []) = 0 := rfl
        simp only [wedgeExt, coeffOf_addExt, hSingle0, ih, Int.add_zero]
    simp [wedgeExt, coeffOf, hR0 v]
  | (m1, c1) :: r1, v, ⟨hm1, hr1⟩, hv => by
    have ih := coeffOf_wedgeExt_oneForms_anticomm q hr1 hv
    have hSplitR : ∀ w : ExtForm,
        coeffOf q (wedgeExt w ((m1, c1) :: r1)) =
          coeffOf q (wedgeExt w (insertTerm m1 c1 [])) + coeffOf q (wedgeExt w r1) := by
      intro w; induction w with
      | nil => simp [wedgeExt, coeffOf]
      | cons hd2 r2 ih2 =>
        rcases hd2 with ⟨m2, c2⟩
        have hZ0 : coeffOf q ([] : ExtForm) = 0 := rfl
        simp only [wedgeExt, coeffOf_addExt, ih2,
          coeffOf_wedgeSingleTerm_insert_right,
          wedgeSingleTerm, coeffOf_insertTerm, hZ0]
        omega
    have hTermAnti : coeffOf q (wedgeSingleTerm m1 c1 v) +
        coeffOf q (wedgeExt v (insertTerm m1 c1 [])) = 0 := by
      clear ih hSplitR
      induction v with
      | nil => simp [wedgeSingleTerm, wedgeExt, coeffOf]
      | cons hd2 r2 ih2 =>
        rcases hd2 with ⟨m2, c2⟩
        rcases hv with ⟨hm2, hr2⟩
        have hSub := ih2 hr2
        have hZ0 : coeffOf q ([] : ExtForm) = 0 := rfl
        simp only [wedgeSingleTerm, coeffOf_insertTerm, wedgeExt, coeffOf_addExt,
          coeffOf_wedgeSingleTerm_insert_right, hZ0]
        have hAnti := basis1_masks_anticomm hm1 hm2 q
        have hFactor :
            (if q = orMasks12 m1 m2 then wedgeSignMasks12 m1 m2 * c1 * c2 else 0) +
            (if q = orMasks12 m2 m1 then wedgeSignMasks12 m2 m1 * c2 * c1 else 0) =
            ((if q = orMasks12 m1 m2 then wedgeSignMasks12 m1 m2 else 0) +
             (if q = orMasks12 m2 m1 then wedgeSignMasks12 m2 m1 else 0)) * (c1 * c2) := by
          have h1 : (if q = orMasks12 m1 m2 then wedgeSignMasks12 m1 m2 * c1 * c2 else 0) =
              (if q = orMasks12 m1 m2 then wedgeSignMasks12 m1 m2 else 0) * (c1 * c2) := by
            split
            · exact Int.mul_assoc _ _ _
            · rw [Int.zero_mul]
          have h2 : (if q = orMasks12 m2 m1 then wedgeSignMasks12 m2 m1 * c2 * c1 else 0) =
              (if q = orMasks12 m2 m1 then wedgeSignMasks12 m2 m1 else 0) * (c1 * c2) := by
            split
            · rw [Int.mul_assoc, Int.mul_comm c2 c1]
            · rw [Int.zero_mul]
          rw [h1, h2, ← Int.add_mul]
        rw [hAnti, Int.zero_mul] at hFactor
        omega
    simp only [wedgeExt, coeffOf_addExt, hSplitR v]
    omega

private theorem coeffOf_wedgeExt_self_oneForm_zero (q : Nat) {u : ExtForm}
    (hu : AllMasks1Form u) : coeffOf q (wedgeExt u u) = 0 := by
  have h := coeffOf_wedgeExt_oneForms_anticomm q hu hu
  omega

private theorem fin3_cases (j : Fin 3) :
    j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ := by
  rcases j with ⟨jv, hjv⟩
  simp only [Fin.mk.injEq]
  omega

private theorem fin6_cases (u : Fin 6) :
    u = ⟨0, by decide⟩ ∨ u = ⟨1, by decide⟩ ∨ u = ⟨2, by decide⟩ ∨
    u = ⟨3, by decide⟩ ∨ u = ⟨4, by decide⟩ ∨ u = ⟨5, by decide⟩ := by
  rcases u with ⟨uv, huv⟩
  simp only [Fin.mk.injEq]
  omega

private theorem allMasks1Form_eisensteinColU (M : EisensteinMat3) (j : Fin 3) :
    AllMasks1Form (eisensteinColU M j) := by
  unfold eisensteinColU
  rcases fin3_cases j with rfl | rfl | rfl <;>
    repeat (first
      | apply allMasks1Form_addExt
      | apply allMasks1Form_scaleExt
      | exact ⟨rfl, trivial⟩)

private theorem allMasks1Form_eisensteinColW (M : EisensteinMat3) (j : Fin 3) :
    AllMasks1Form (eisensteinColW M j) := by
  unfold eisensteinColW
  rcases fin3_cases j with rfl | rfl | rfl <;>
    repeat (first
      | apply allMasks1Form_addExt
      | apply allMasks1Form_scaleExt
      | exact ⟨rfl, trivial⟩)

private theorem coeffOf_icScaledDeriv33_colU (M : EisensteinMat3) (j : Fin 3) (q : Nat) :
    coeffOf q (icScaledDeriv33 (eisensteinColU M j)) =
      coeffOf q (eisensteinColU M j) + 2 * coeffOf q (eisensteinColW M j) := by
  unfold eisensteinColU eisensteinColW icScaledDeriv33
  have b0 : icScaledDeriv icPols33 (basis1 0) = [(1, 1), (2, 2)] := rfl
  have b2 : icScaledDeriv icPols33 (basis1 2) = [(4, 1), (8, 2)] := rfl
  have b4 : icScaledDeriv icPols33 (basis1 4) = [(16, 1), (32, 2)] := rfl
  have b6 : icScaledDeriv icPols33 (basis1 6) = [(64, -1), (128, -2)] := rfl
  have b7 : icScaledDeriv icPols33 (basis1 7) = [(64, 2), (128, 1)] := rfl
  have b8 : icScaledDeriv icPols33 (basis1 8) = [(256, -1), (512, -2)] := rfl
  have b9 : icScaledDeriv icPols33 (basis1 9) = [(256, 2), (512, 1)] := rfl
  have b10 : icScaledDeriv icPols33 (basis1 10) = [(1024, -1), (2048, -2)] := rfl
  have b11 : icScaledDeriv icPols33 (basis1 11) = [(1024, 2), (2048, 1)] := rfl
  have hBas : basis1 0 = [(1, 1)] ∧ basis1 1 = [(2, 1)] ∧ basis1 2 = [(4, 1)] ∧
      basis1 3 = [(8, 1)] ∧ basis1 4 = [(16, 1)] ∧ basis1 5 = [(32, 1)] ∧
      basis1 6 = [(64, 1)] ∧ basis1 7 = [(128, 1)] ∧ basis1 8 = [(256, 1)] ∧
      basis1 9 = [(512, 1)] ∧ basis1 10 = [(1024, 1)] ∧ basis1 11 = [(2048, 1)] :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hBas with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  have m0 : 2 * (⟨0, by decide⟩ : Fin 3).val = 0 ∧ 2 * (⟨0, by decide⟩ : Fin 3).val + 1 = 1 := ⟨rfl, rfl⟩
  have m1 : 2 * (⟨1, by decide⟩ : Fin 3).val = 2 ∧ 2 * (⟨1, by decide⟩ : Fin 3).val + 1 = 3 := ⟨rfl, rfl⟩
  have m2 : 2 * (⟨2, by decide⟩ : Fin 3).val = 4 ∧ 2 * (⟨2, by decide⟩ : Fin 3).val + 1 = 5 := ⟨rfl, rfl⟩
  rcases fin3_cases j with rfl | rfl | rfl <;>
  · simp only [coeffOf_icScaledDeriv_addExt, coeffOf_icScaledDeriv_scaleExt,
      coeffOf_addExt, coeffOf_scaleExt]
    try rw [m0.2, m0.1]
    try rw [m1.2, m1.1]
    try rw [m2.2, m2.1]
    try rw [b0]
    try rw [b2]
    try rw [b4]
    rw [b6, b7, b8, b9, b10, b11, e6, e7, e8, e9, e10, e11]
    try rw [e0, e1]
    try rw [e2, e3]
    try rw [e4, e5]
    if hq1 : q = 1 then subst hq1; dsimp [coeffOf]; omega
    else if hq2 : q = 2 then subst hq2; dsimp [coeffOf]; omega
    else if hq4 : q = 4 then subst hq4; dsimp [coeffOf]; omega
    else if hq8 : q = 8 then subst hq8; dsimp [coeffOf]; omega
    else if hq16 : q = 16 then subst hq16; dsimp [coeffOf]; omega
    else if hq32 : q = 32 then subst hq32; dsimp [coeffOf]; omega
    else if hq64 : q = 64 then subst hq64; dsimp [coeffOf]; omega
    else if hq128 : q = 128 then subst hq128; dsimp [coeffOf]; omega
    else if hq256 : q = 256 then subst hq256; dsimp [coeffOf]; omega
    else if hq512 : q = 512 then subst hq512; dsimp [coeffOf]; omega
    else if hq1024 : q = 1024 then subst hq1024; dsimp [coeffOf]; omega
    else if hq2048 : q = 2048 then subst hq2048; dsimp [coeffOf]; omega
    else
      simp [coeffOf, hq1, hq2, hq4, hq8, hq16, hq32, hq64, hq128, hq256, hq512, hq1024, hq2048]

private theorem coeffOf_icScaledDeriv33_colW (M : EisensteinMat3) (j : Fin 3) (q : Nat) :
    coeffOf q (icScaledDeriv33 (eisensteinColW M j)) =
      (-2) * coeffOf q (eisensteinColU M j) + (-1) * coeffOf q (eisensteinColW M j) := by
  unfold eisensteinColU eisensteinColW icScaledDeriv33
  have b1 : icScaledDeriv icPols33 (basis1 1) = [(1, -2), (2, -1)] := rfl
  have b3 : icScaledDeriv icPols33 (basis1 3) = [(4, -2), (8, -1)] := rfl
  have b5 : icScaledDeriv icPols33 (basis1 5) = [(16, -2), (32, -1)] := rfl
  have b6 : icScaledDeriv icPols33 (basis1 6) = [(64, -1), (128, -2)] := rfl
  have b7 : icScaledDeriv icPols33 (basis1 7) = [(64, 2), (128, 1)] := rfl
  have b8 : icScaledDeriv icPols33 (basis1 8) = [(256, -1), (512, -2)] := rfl
  have b9 : icScaledDeriv icPols33 (basis1 9) = [(256, 2), (512, 1)] := rfl
  have b10 : icScaledDeriv icPols33 (basis1 10) = [(1024, -1), (2048, -2)] := rfl
  have b11 : icScaledDeriv icPols33 (basis1 11) = [(1024, 2), (2048, 1)] := rfl
  have hBas : basis1 0 = [(1, 1)] ∧ basis1 1 = [(2, 1)] ∧ basis1 2 = [(4, 1)] ∧
      basis1 3 = [(8, 1)] ∧ basis1 4 = [(16, 1)] ∧ basis1 5 = [(32, 1)] ∧
      basis1 6 = [(64, 1)] ∧ basis1 7 = [(128, 1)] ∧ basis1 8 = [(256, 1)] ∧
      basis1 9 = [(512, 1)] ∧ basis1 10 = [(1024, 1)] ∧ basis1 11 = [(2048, 1)] :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hBas with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  have m0 : 2 * (⟨0, by decide⟩ : Fin 3).val = 0 ∧ 2 * (⟨0, by decide⟩ : Fin 3).val + 1 = 1 := ⟨rfl, rfl⟩
  have m1 : 2 * (⟨1, by decide⟩ : Fin 3).val = 2 ∧ 2 * (⟨1, by decide⟩ : Fin 3).val + 1 = 3 := ⟨rfl, rfl⟩
  have m2 : 2 * (⟨2, by decide⟩ : Fin 3).val = 4 ∧ 2 * (⟨2, by decide⟩ : Fin 3).val + 1 = 5 := ⟨rfl, rfl⟩
  rcases fin3_cases j with rfl | rfl | rfl <;>
  · simp only [coeffOf_icScaledDeriv_addExt, coeffOf_icScaledDeriv_scaleExt,
      coeffOf_addExt, coeffOf_scaleExt]
    try rw [m0.2, m0.1]
    try rw [m1.2, m1.1]
    try rw [m2.2, m2.1]
    try rw [b1]
    try rw [b3]
    try rw [b5]
    rw [b6, b7, b8, b9, b10, b11, e6, e7, e8, e9, e10, e11]
    try rw [e0, e1]
    try rw [e2, e3]
    try rw [e4, e5]
    if hq1 : q = 1 then subst hq1; dsimp [coeffOf]; omega
    else if hq2 : q = 2 then subst hq2; dsimp [coeffOf]; omega
    else if hq4 : q = 4 then subst hq4; dsimp [coeffOf]; omega
    else if hq8 : q = 8 then subst hq8; dsimp [coeffOf]; omega
    else if hq16 : q = 16 then subst hq16; dsimp [coeffOf]; omega
    else if hq32 : q = 32 then subst hq32; dsimp [coeffOf]; omega
    else if hq64 : q = 64 then subst hq64; dsimp [coeffOf]; omega
    else if hq128 : q = 128 then subst hq128; dsimp [coeffOf]; omega
    else if hq256 : q = 256 then subst hq256; dsimp [coeffOf]; omega
    else if hq512 : q = 512 then subst hq512; dsimp [coeffOf]; omega
    else if hq1024 : q = 1024 then subst hq1024; dsimp [coeffOf]; omega
    else if hq2048 : q = 2048 then subst hq2048; dsimp [coeffOf]; omega
    else
      simp [coeffOf, hq1, hq2, hq4, hq8, hq16, hq32, hq64, hq128, hq256, hq512, hq1024, hq2048]

private theorem icScaledDeriv33_eisensteinColU_eq (M : EisensteinMat3) (j : Fin 3) :
    icScaledDeriv33 (eisensteinColU M j) =
      normalizeExt (addExt (eisensteinColU M j) (scaleExt 2 (eisensteinColW M j))) := by
  apply @canonicalExt_ext (icScaledDeriv33 (eisensteinColU M j)) _
    (canonicalExt_icScaledDeriv icPols33 _) (canonicalExt_normalizeExt _)
  intro q
  rw [coeffOf_normalizeExt, coeffOf_addExt, coeffOf_scaleExt, coeffOf_icScaledDeriv33_colU]

private theorem icScaledDeriv33_eisensteinColW_eq (M : EisensteinMat3) (j : Fin 3) :
    icScaledDeriv33 (eisensteinColW M j) =
      normalizeExt (addExt (scaleExt (-2) (eisensteinColU M j))
        (scaleExt (-1) (eisensteinColW M j))) := by
  apply @canonicalExt_ext (icScaledDeriv33 (eisensteinColW M j)) _
    (canonicalExt_icScaledDeriv icPols33 _) (canonicalExt_normalizeExt _)
  intro q
  rw [coeffOf_normalizeExt, coeffOf_addExt, coeffOf_scaleExt, coeffOf_scaleExt,
    coeffOf_icScaledDeriv33_colW]

private theorem coeffOf_wedgeExt_normalize_left (q : Nat) :
    ∀ (u v : ExtForm), coeffOf q (wedgeExt (normalizeExt u) v) = coeffOf q (wedgeExt u v)
  | [], _ => rfl
  | (m, c) :: rest, v => by
    simp only [normalizeExt, coeffOf_wedgeExt_insert_left,
      coeffOf_wedgeExt_normalize_left q rest v, wedgeExt, coeffOf_addExt]

private theorem coeffOf_wedgeExt_normalize_right (q : Nat) :
    ∀ (u v : ExtForm), coeffOf q (wedgeExt u (normalizeExt v)) = coeffOf q (wedgeExt u v)
  | [], _ => rfl
  | (m1, c1) :: rest, v => by
    have hSingle : ∀ w : ExtForm,
        coeffOf q (wedgeSingleTerm m1 c1 (normalizeExt w)) = coeffOf q (wedgeSingleTerm m1 c1 w) := by
      intro w; induction w with
      | nil => rfl
      | cons hd rw ih =>
        rcases hd with ⟨m2, c2⟩
        simp only [normalizeExt, coeffOf_wedgeSingleTerm_insert_right,
          ih, wedgeSingleTerm, coeffOf_insertTerm]
    simp only [wedgeExt, coeffOf_addExt, hSingle, coeffOf_wedgeExt_normalize_right q rest v]

private theorem icScaledDeriv33_eisensteinCol2Form (M : EisensteinMat3) (j : Fin 3) :
    icScaledDeriv33 (eisensteinCol2Form M j) = [] := by
  apply @canonicalExt_ext (icScaledDeriv33 (eisensteinCol2Form M j)) []
    (canonicalExt_icScaledDeriv icPols33 _) trivial
  intro q
  have hZ : coeffOf q ([] : ExtForm) = 0 := rfl
  rw [hZ]
  unfold eisensteinCol2Form icScaledDeriv33
  rw [icScaledDeriv_wedgeExt icPols33 rfl]
  change coeffOf q (addExt
      (wedgeExt (icScaledDeriv33 (eisensteinColU M j)) (eisensteinColW M j))
      (wedgeExt (eisensteinColU M j) (icScaledDeriv33 (eisensteinColW M j)))) = 0
  rw [coeffOf_addExt, icScaledDeriv33_eisensteinColU_eq, icScaledDeriv33_eisensteinColW_eq,
    coeffOf_wedgeExt_normalize_left, coeffOf_wedgeExt_normalize_right,
    ← wedgeExtK_six, ← wedgeExtK_six (eisensteinColU M j),
    coeffOf_wedgeExtK_add_left, coeffOf_wedgeExtK_add_right,
    coeffOf_wedgeExtK_scale_left, coeffOf_wedgeExtK_scale_right, coeffOf_wedgeExtK_scale_right,
    wedgeExtK_six, wedgeExtK_six, wedgeExtK_six,
    coeffOf_wedgeExt_self_oneForm_zero q (allMasks1Form_eisensteinColU M j),
    coeffOf_wedgeExt_self_oneForm_zero q (allMasks1Form_eisensteinColW M j)]
  omega

private theorem icScaledDeriv33_eisensteinMatrixGraphClass (M : EisensteinMat3) :
    icScaledDeriv33 (eisensteinMatrixGraphClass M) = [] := by
  unfold eisensteinMatrixGraphClass icScaledDeriv33
  apply icScaledDeriv_wedge_zero icPols33 rfl
  · apply icScaledDeriv_wedge_zero icPols33 rfl
    · exact icScaledDeriv33_eisensteinCol2Form M ⟨0, by decide⟩
    · exact icScaledDeriv33_eisensteinCol2Form M ⟨1, by decide⟩
  · exact icScaledDeriv33_eisensteinCol2Form M ⟨2, by decide⟩

private theorem eisensteinMatrixGraphClass_diag_eq (a b c : EisensteinInt) :
    eisensteinMatrixGraphClass (diagEisensteinMat3 a b c) =
      eisensteinDiagGraphClass a.1 a.2 b.1 b.2 c.1 c.2 := by
  have hCol0 : eisensteinCol2Form (diagEisensteinMat3 a b c) ⟨0, by decide⟩ =
      eisensteinFactorGraph2 0 3 a.1 a.2 := by
    have hu : eisensteinColU (diagEisensteinMat3 a b c) ⟨0, by decide⟩ =
        addExt (basis1 0) (addExt (scaleExt a.1 (basis1 6)) (scaleExt a.2 (basis1 7))) := by
      apply canonicalExt_ext
      · unfold eisensteinColU; repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · intro q; simp [eisensteinColU, diagEisensteinMat3, coeffOf_addExt, coeffOf_scaleExt]
    have hw : eisensteinColW (diagEisensteinMat3 a b c) ⟨0, by decide⟩ =
        addExt (basis1 1) (addExt (scaleExt (a.2 - a.1) (basis1 6)) (scaleExt (-a.1) (basis1 7))) := by
      apply canonicalExt_ext
      · unfold eisensteinColW; repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · intro q; simp [eisensteinColW, diagEisensteinMat3, coeffOf_addExt, coeffOf_scaleExt]
    unfold eisensteinCol2Form eisensteinFactorGraph2
    rw [hu, hw]
  have hCol1 : eisensteinCol2Form (diagEisensteinMat3 a b c) ⟨1, by decide⟩ =
      eisensteinFactorGraph2 1 4 b.1 b.2 := by
    have hu : eisensteinColU (diagEisensteinMat3 a b c) ⟨1, by decide⟩ =
        addExt (basis1 2) (addExt (scaleExt b.1 (basis1 8)) (scaleExt b.2 (basis1 9))) := by
      apply canonicalExt_ext
      · unfold eisensteinColU; repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · intro q; simp [eisensteinColU, diagEisensteinMat3, coeffOf_addExt, coeffOf_scaleExt]
    have hw : eisensteinColW (diagEisensteinMat3 a b c) ⟨1, by decide⟩ =
        addExt (basis1 3) (addExt (scaleExt (b.2 - b.1) (basis1 8)) (scaleExt (-b.1) (basis1 9))) := by
      apply canonicalExt_ext
      · unfold eisensteinColW; repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · intro q; simp [eisensteinColW, diagEisensteinMat3, coeffOf_addExt, coeffOf_scaleExt]
    unfold eisensteinCol2Form eisensteinFactorGraph2
    rw [hu, hw]
  have hCol2 : eisensteinCol2Form (diagEisensteinMat3 a b c) ⟨2, by decide⟩ =
      eisensteinFactorGraph2 2 5 c.1 c.2 := by
    have hu : eisensteinColU (diagEisensteinMat3 a b c) ⟨2, by decide⟩ =
        addExt (basis1 4) (addExt (scaleExt c.1 (basis1 10)) (scaleExt c.2 (basis1 11))) := by
      apply canonicalExt_ext
      · unfold eisensteinColU; repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · intro q; simp [eisensteinColU, diagEisensteinMat3, coeffOf_addExt, coeffOf_scaleExt]
    have hw : eisensteinColW (diagEisensteinMat3 a b c) ⟨2, by decide⟩ =
        addExt (basis1 5) (addExt (scaleExt (c.2 - c.1) (basis1 10)) (scaleExt (-c.1) (basis1 11))) := by
      apply canonicalExt_ext
      · unfold eisensteinColW; repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · repeat (first | apply canonicalExt_addExt | apply canonicalExt_scaleExt | exact ⟨by decide, trivial, trivial⟩)
      · intro q; simp [eisensteinColW, diagEisensteinMat3, coeffOf_addExt, coeffOf_scaleExt]
    unfold eisensteinCol2Form eisensteinFactorGraph2
    rw [hu, hw]
  unfold eisensteinMatrixGraphClass eisensteinDiagGraphClass
  rw [hCol0, hCol1, hCol2]

-- Fast `O(1)` algebraic proof that `coeffOf 63 (eisensteinMatrixGraphClass M) = 1` for ALL `M ∈ M_3(Z[ω])`
-- (avoiding 9,261-term kernel WHNF expansion on dense non-diagonal matrices like `M_coupled`):
private theorem le_pairOr_left (r1 r2 : Nat) (hr1 : r1 < 4) (hr2 : r2 < 4) :
    r1 ≤ pairOr r1 r2 := by
  match r1 with
  | 0 | 1 | 2 | 3 =>
    match r2 with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hr2)
  | n + 4 => exact False.elim (not_lt_four_of_add_four n hr1)

private theorem le_pairOr_right (r1 r2 : Nat) (hr1 : r1 < 4) (hr2 : r2 < 4) :
    r2 ≤ pairOr r1 r2 := by
  match r1 with
  | 0 | 1 | 2 | 3 =>
    match r2 with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 => exact False.elim (not_lt_four_of_add_four m hr2)
  | n + 4 => exact False.elim (not_lt_four_of_add_four n hr1)

private def pow4 : Nat → Nat
  | 0 => 1
  | k + 1 => 4 * pow4 k

private theorem le_orPairs_left :
    ∀ (k m1 m2 : Nat), m1 < pow4 k → m1 ≤ orPairs k m1 m2
  | 0, m1, m2, hm1 => by simp [orPairs, pow4] at hm1 ⊢; omega
  | k + 1, m1, m2, hm1 => by
    have hr1 : m1 % 4 < 4 := Nat.mod_lt m1 four_pos
    have hr2 : m2 % 4 < 4 := Nat.mod_lt m2 four_pos
    simp only [pow4] at hm1
    have hDivLt : m1 / 4 < pow4 k := by omega
    have ih := le_orPairs_left k (m1 / 4) (m2 / 4) hDivLt
    have hp := le_pairOr_left (m1 % 4) (m2 % 4) hr1 hr2
    have hDecomp := Nat.div_add_mod m1 4
    unfold orPairs
    omega

private theorem le_orPairs_right :
    ∀ (k m1 m2 : Nat), m2 < pow4 k → m2 ≤ orPairs k m1 m2
  | 0, m1, m2, hm2 => by simp [orPairs, pow4] at hm2 ⊢; omega
  | k + 1, m1, m2, hm2 => by
    have hr1 : m1 % 4 < 4 := Nat.mod_lt m1 four_pos
    have hr2 : m2 % 4 < 4 := Nat.mod_lt m2 four_pos
    simp only [pow4] at hm2
    have hDivLt : m2 / 4 < pow4 k := by omega
    have ih := le_orPairs_right k (m1 / 4) (m2 / 4) hDivLt
    have hp := le_pairOr_right (m1 % 4) (m2 % 4) hr1 hr2
    have hDecomp := Nat.div_add_mod m2 4
    unfold orPairs
    omega

private theorem orPairs_lt_pow4 :
    ∀ (k m1 m2 : Nat), m1 < pow4 k → m2 < pow4 k → orPairs k m1 m2 < pow4 k
  | 0, m1, m2, hm1, hm2 => by
    simp only [pow4] at hm1 hm2
    have h1 : m1 = 0 := by omega
    have h2 : m2 = 0 := by omega
    subst h1; subst h2
    decide
  | k + 1, m1, m2, hm1, hm2 => by
    simp only [pow4] at hm1 hm2
    have hp : pairOr (m1 % 4) (m2 % 4) < 4 :=
      pairOr_lt_four _ _ (Nat.mod_lt m1 four_pos) (Nat.mod_lt m2 four_pos)
    have ih := orPairs_lt_pow4 k (m1 / 4) (m2 / 4) (by omega) (by omega)
    unfold orPairs pow4
    omega

private def AllMasksLt4096 : ExtForm → Prop
  | [] => True
  | (m, _) :: rest => m < 4096 ∧ AllMasksLt4096 rest

private def AllMasksLt64 : ExtForm → Prop
  | [] => True
  | (m, _) :: rest => m < 64 ∧ AllMasksLt64 rest

private theorem allMasksLt4096_insertTerm {m : Nat} (c : Int) (hm : m < 4096) :
    ∀ {u : ExtForm}, AllMasksLt4096 u → AllMasksLt4096 (insertTerm m c u)
  | [], _ => by
    unfold insertTerm
    split
    · trivial
    · exact ⟨hm, trivial⟩
  | (m0, c0) :: rest, ⟨h0, hTail⟩ => by
    unfold insertTerm
    split
    · split
      · exact ⟨h0, hTail⟩
      · exact ⟨hm, h0, hTail⟩
    · split
      · try dsimp only
        split
        · exact hTail
        · exact ⟨h0, hTail⟩
      · exact ⟨h0, allMasksLt4096_insertTerm c hm hTail⟩

private theorem allMasksLt4096_addExt :
    ∀ {u v : ExtForm}, AllMasksLt4096 u → AllMasksLt4096 v → AllMasksLt4096 (addExt u v)
  | [], _, _, hv => hv
  | (_, c) :: _, _, ⟨hm, hRest⟩, hv =>
    allMasksLt4096_insertTerm c hm (allMasksLt4096_addExt hRest hv)

private theorem allMasksLt4096_scaleExt (s : Int) :
    ∀ {u : ExtForm}, AllMasksLt4096 u → AllMasksLt4096 (scaleExt s u)
  | [], _ => trivial
  | (_, c) :: _, ⟨hm, hRest⟩ =>
    allMasksLt4096_insertTerm (s * c) hm (allMasksLt4096_scaleExt s hRest)

private theorem allMasksLt4096_wedgeSingleTerm {m1 : Nat} (hm1 : m1 < 4096) (c1 : Int) :
    ∀ {v : ExtForm}, AllMasksLt4096 v → AllMasksLt4096 (wedgeSingleTerm m1 c1 v)
  | [], _ => trivial
  | (m2, _) :: rest, ⟨hm2, hRest⟩ => by
    have hLt : orMasks12 m1 m2 < 4096 := orPairs_lt_pow4 6 m1 m2 hm1 hm2
    exact allMasksLt4096_insertTerm _ hLt (allMasksLt4096_wedgeSingleTerm hm1 c1 hRest)

private theorem allMasksLt4096_wedgeExt :
    ∀ {u v : ExtForm}, AllMasksLt4096 u → AllMasksLt4096 v → AllMasksLt4096 (wedgeExt u v)
  | [], _, _, _ => trivial
  | (_, c1) :: _, _, ⟨hm1, hRest⟩, hv =>
    allMasksLt4096_addExt (allMasksLt4096_wedgeSingleTerm hm1 c1 hv)
      (allMasksLt4096_wedgeExt hRest hv)

private theorem allMasksLt64_insertTerm {m : Nat} (c : Int) (hm : m < 64) :
    ∀ {u : ExtForm}, AllMasksLt64 u → AllMasksLt64 (insertTerm m c u)
  | [], _ => by
    unfold insertTerm
    split
    · trivial
    · exact ⟨hm, trivial⟩
  | (m0, c0) :: rest, ⟨h0, hTail⟩ => by
    unfold insertTerm
    split
    · split
      · exact ⟨h0, hTail⟩
      · exact ⟨hm, h0, hTail⟩
    · split
      · try dsimp only
        split
        · exact hTail
        · exact ⟨h0, hTail⟩
      · exact ⟨h0, allMasksLt64_insertTerm c hm hTail⟩

private def truncLow6 : ExtForm → ExtForm
  | [] => []
  | (m, c) :: rest => if m < 64 then insertTerm m c (truncLow6 rest) else truncLow6 rest

private theorem canonicalExt_truncLow6 :
    ∀ u : ExtForm, CanonicalExt (truncLow6 u)
  | [] => trivial
  | (m, c) :: rest => by
    unfold truncLow6
    split
    · exact canonicalExt_insertTerm m c (canonicalExt_truncLow6 rest)
    · exact canonicalExt_truncLow6 rest

private theorem allMasksLt64_truncLow6 :
    ∀ u : ExtForm, AllMasksLt64 (truncLow6 u)
  | [] => trivial
  | (m, c) :: rest => by
    unfold truncLow6
    if hm : m < 64 then
      simp only [hm, ↓reduceIte]
      exact allMasksLt64_insertTerm c hm (allMasksLt64_truncLow6 rest)
    else
      simp only [hm, ↓reduceIte]
      exact allMasksLt64_truncLow6 rest

private theorem coeffOf_truncLow6_of_lt64 {q : Nat} (hq : q < 64) :
    ∀ u : ExtForm, coeffOf q (truncLow6 u) = coeffOf q u
  | [] => rfl
  | (m, c) :: rest => by
    unfold truncLow6
    if hm : m < 64 then
      simp [hm, coeffOf_insertTerm, coeffOf_truncLow6_of_lt64 hq rest, coeffOf]
    else
      have hne : q ≠ m := by omega
      simp [hm, coeffOf_truncLow6_of_lt64 hq rest, coeffOf, hne]

private theorem coeffOf_zero_of_allMasksLt64 {u : ExtForm} (hu : AllMasksLt64 u)
    {q : Nat} (hq : ¬ (q < 64)) : coeffOf q u = 0 := by
  induction u with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    rcases hu with ⟨hm, hRest⟩
    have hne : q ≠ m := by omega
    simp [coeffOf, hne, ih hRest]

private theorem truncLow6_eq_of_low6_eq {u target : ExtForm}
    (hCan : CanonicalExt target) (hLt : AllMasksLt64 target)
    (hEq : ∀ q : Nat, q < 64 → coeffOf q u = coeffOf q target) :
    truncLow6 u = target := by
  apply canonicalExt_ext (canonicalExt_truncLow6 u) hCan
  intro q
  if hq : q < 64 then
    rw [coeffOf_truncLow6_of_lt64 hq u, hEq q hq]
  else
    rw [coeffOf_zero_of_allMasksLt64 (allMasksLt64_truncLow6 u) hq,
      coeffOf_zero_of_allMasksLt64 hLt hq]

private theorem coeffOf_wedgeSingleTerm_truncLow6_right {q m1 : Nat} (hq : q < 64) (c1 : Int) :
    ∀ {v : ExtForm}, AllMasksLt4096 v →
      coeffOf q (wedgeSingleTerm m1 c1 v) = coeffOf q (wedgeSingleTerm m1 c1 (truncLow6 v))
  | [], _ => rfl
  | (m2, c2) :: rest, ⟨hm2, hRest⟩ => by
    have hCons : truncLow6 ((m2, c2) :: rest) =
        if m2 < 64 then insertTerm m2 c2 (truncLow6 rest) else truncLow6 rest := rfl
    rw [hCons]
    if hLow2 : m2 < 64 then
      simp only [hLow2, ↓reduceIte, wedgeSingleTerm, coeffOf_insertTerm,
        coeffOf_wedgeSingleTerm_insert_right,
        coeffOf_wedgeSingleTerm_truncLow6_right hq c1 hRest]
      try omega
    else
      have hGe : 64 ≤ orMasks12 m1 m2 := by
        have hLe := le_orPairs_right 6 m1 m2 hm2
        unfold orMasks12
        omega
      have hNe : q ≠ orMasks12 m1 m2 := by omega
      simp only [hLow2, ↓reduceIte, wedgeSingleTerm, coeffOf_insertTerm, hNe,
        coeffOf_wedgeSingleTerm_truncLow6_right hq c1 hRest, Int.zero_add]

private theorem coeffOf_wedgeExt_truncLow6 {q : Nat} (hq : q < 64) :
    ∀ {u v : ExtForm}, AllMasksLt4096 u → AllMasksLt4096 v →
      coeffOf q (wedgeExt u v) = coeffOf q (wedgeExt (truncLow6 u) (truncLow6 v))
  | [], _, _, _ => rfl
  | (m1, c1) :: rest, v, ⟨hm1, hRest⟩, hv => by
    have hCons : truncLow6 ((m1, c1) :: rest) =
        if m1 < 64 then insertTerm m1 c1 (truncLow6 rest) else truncLow6 rest := rfl
    rw [hCons]
    if hLow1 : m1 < 64 then
      simp only [hLow1, ↓reduceIte, wedgeExt, coeffOf_addExt, coeffOf_wedgeExt_insert_left,
        coeffOf_wedgeSingleTerm_truncLow6_right hq c1 hv,
        coeffOf_wedgeExt_truncLow6 hq hRest hv]
    else
      have hSingleZero : ∀ w : ExtForm, coeffOf q (wedgeSingleTerm m1 c1 w) = 0 := by
        intro w; induction w with
        | nil => rfl
        | cons hd rw ih =>
          rcases hd with ⟨m2, c2⟩
          have hGe : 64 ≤ orMasks12 m1 m2 := by
            have hLe := le_orPairs_left 6 m1 m2 hm1
            unfold orMasks12
            omega
          have hNe : q ≠ orMasks12 m1 m2 := by omega
          simp only [wedgeSingleTerm, coeffOf_insertTerm, hNe, ↓reduceIte, ih, Int.zero_add]
      simp only [hLow1, ↓reduceIte, wedgeExt, coeffOf_addExt, hSingleZero v,
        coeffOf_wedgeExt_truncLow6 hq hRest hv, Int.zero_add]

private theorem allMasksLt4096_eisensteinColU (M : EisensteinMat3) (j : Fin 3) :
    AllMasksLt4096 (eisensteinColU M j) := by
  unfold eisensteinColU
  rcases fin3_cases j with rfl | rfl | rfl <;>
    repeat (first
      | apply allMasksLt4096_addExt
      | apply allMasksLt4096_scaleExt
      | exact ⟨by decide, trivial⟩)

private theorem allMasksLt4096_eisensteinColW (M : EisensteinMat3) (j : Fin 3) :
    AllMasksLt4096 (eisensteinColW M j) := by
  unfold eisensteinColW
  rcases fin3_cases j with rfl | rfl | rfl <;>
    repeat (first
      | apply allMasksLt4096_addExt
      | apply allMasksLt4096_scaleExt
      | exact ⟨by decide, trivial⟩)

private theorem allMasksLt4096_eisensteinCol2Form (M : EisensteinMat3) (j : Fin 3) :
    AllMasksLt4096 (eisensteinCol2Form M j) :=
  allMasksLt4096_wedgeExt (allMasksLt4096_eisensteinColU M j) (allMasksLt4096_eisensteinColW M j)

private theorem coeffOf_basis1_high_zero {q k : Nat} (hq : q < 64) (hk : 64 ≤ 1 <<< k) :
    coeffOf q (basis1 k) = 0 := by
  unfold basis1
  have hne : q ≠ 1 <<< k := by omega
  simp [coeffOf, hne]

private theorem truncLow6_eisensteinColU (M : EisensteinMat3) (j : Fin 3) :
    truncLow6 (eisensteinColU M j) = basis1 (2 * j.val) := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
  · apply truncLow6_eq_of_low6_eq
    · exact ⟨by decide, trivial, trivial⟩
    · exact ⟨by decide, trivial⟩
    · intro q hq
      unfold eisensteinColU
      simp only [coeffOf_addExt, coeffOf_scaleExt,
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 6),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 7),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 8),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 9),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 10),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 11),
        Int.mul_zero, Int.add_zero]

private theorem truncLow6_eisensteinColW (M : EisensteinMat3) (j : Fin 3) :
    truncLow6 (eisensteinColW M j) = basis1 (2 * j.val + 1) := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
  · apply truncLow6_eq_of_low6_eq
    · exact ⟨by decide, trivial, trivial⟩
    · exact ⟨by decide, trivial⟩
    · intro q hq
      unfold eisensteinColW
      simp only [coeffOf_addExt, coeffOf_scaleExt,
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 6),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 7),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 8),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 9),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 10),
        coeffOf_basis1_high_zero hq (by decide : 64 ≤ 1 <<< 11),
        Int.mul_zero, Int.add_zero]

private theorem truncLow6_eisensteinCol2Form (M : EisensteinMat3) :
    truncLow6 (eisensteinCol2Form M ⟨0, by decide⟩) = [(3, 1)] ∧
    truncLow6 (eisensteinCol2Form M ⟨1, by decide⟩) = [(12, 1)] ∧
    truncLow6 (eisensteinCol2Form M ⟨2, by decide⟩) = [(48, 1)] := by
  refine ⟨?_, ?_, ?_⟩
  · apply truncLow6_eq_of_low6_eq
    · exact ⟨by decide, trivial, trivial⟩
    · exact ⟨by decide, trivial⟩
    · intro q hq
      unfold eisensteinCol2Form
      rw [coeffOf_wedgeExt_truncLow6 hq (allMasksLt4096_eisensteinColU M _) (allMasksLt4096_eisensteinColW M _),
        truncLow6_eisensteinColU, truncLow6_eisensteinColW]
      rfl
  · apply truncLow6_eq_of_low6_eq
    · exact ⟨by decide, trivial, trivial⟩
    · exact ⟨by decide, trivial⟩
    · intro q hq
      unfold eisensteinCol2Form
      rw [coeffOf_wedgeExt_truncLow6 hq (allMasksLt4096_eisensteinColU M _) (allMasksLt4096_eisensteinColW M _),
        truncLow6_eisensteinColU, truncLow6_eisensteinColW]
      rfl
  · apply truncLow6_eq_of_low6_eq
    · exact ⟨by decide, trivial, trivial⟩
    · exact ⟨by decide, trivial⟩
    · intro q hq
      unfold eisensteinCol2Form
      rw [coeffOf_wedgeExt_truncLow6 hq (allMasksLt4096_eisensteinColU M _) (allMasksLt4096_eisensteinColW M _),
        truncLow6_eisensteinColU, truncLow6_eisensteinColW]
      rfl

private theorem coeffOf_63_eisensteinMatrixGraphClass (M : EisensteinMat3) :
    coeffOf 63 (eisensteinMatrixGraphClass M) = 1 := by
  rcases truncLow6_eisensteinCol2Form M with ⟨h0, h1, h2⟩
  have h01 : truncLow6 (wedgeExt (eisensteinCol2Form M ⟨0, by decide⟩)
      (eisensteinCol2Form M ⟨1, by decide⟩)) = [(15, 1)] := by
    apply truncLow6_eq_of_low6_eq
    · exact ⟨by decide, trivial, trivial⟩
    · exact ⟨by decide, trivial⟩
    · intro q hq
      rw [coeffOf_wedgeExt_truncLow6 hq
        (allMasksLt4096_eisensteinCol2Form M _) (allMasksLt4096_eisensteinCol2Form M _),
        h0, h1]
      rfl
  unfold eisensteinMatrixGraphClass
  rw [coeffOf_wedgeExt_truncLow6 (by decide : 63 < 64)
    (allMasksLt4096_wedgeExt (allMasksLt4096_eisensteinCol2Form M _) (allMasksLt4096_eisensteinCol2Form M _))
    (allMasksLt4096_eisensteinCol2Form M _), h01, h2]
  rfl

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

-- Fast algebraic `DSplitAvg` proofs (0 kernel WHNF expansion of `T6 (T6 DSplit)`):
private theorem DSplit_T6_order3 : T6 (T6 (T6 DSplit)) = DSplit := by
  have h1 : liftJExt (liftJExt (liftJExt dSplit1)) = dSplit1 := rfl
  have h2 : liftJExt (liftJExt (liftJExt dSplit2)) = dSplit2 := rfl
  have h3 : liftJExt (liftJExt (liftJExt dSplit3)) = dSplit3 := rfl
  unfold DSplit T6
  rw [liftJExt_wedgeExt, liftJExt_wedgeExt, liftJExt_wedgeExt,
    liftJExt_wedgeExt, liftJExt_wedgeExt, liftJExt_wedgeExt, h1, h2, h3]

private theorem T6_DSplitAvg_eq : T6 DSplitAvg = DSplitAvg := by
  apply canonicalExt_ext (canonicalExt_liftJExt _)
    (canonicalExt_addExt _ (canonicalExt_liftJExt _))
  intro q
  unfold DSplitAvg T6
  rw [coeffOf_liftJExt_addExt, coeffOf_liftJExt_addExt, coeffOf_addExt, coeffOf_addExt]
  have h3 : liftJExt (liftJExt (liftJExt DSplit)) = DSplit := DSplit_T6_order3
  rw [h3]
  omega

private theorem icScaledDeriv33_DSplit_eq : icScaledDeriv33 DSplit = [] := by
  unfold DSplit icScaledDeriv33
  apply icScaledDeriv_wedge_zero icPols33 rfl (by rfl)
  exact icScaledDeriv_wedge_zero icPols33 rfl (by rfl) (by rfl)

private theorem icScaledDeriv33_DSplitAvg_eq : icScaledDeriv33 DSplitAvg = [] := by
  have hT1 : icScaledDeriv33 (T6 DSplit) = [] := by
    unfold DSplit T6 icScaledDeriv33
    rw [liftJExt_wedgeExt, liftJExt_wedgeExt]
    apply icScaledDeriv_wedge_zero icPols33 rfl (by rfl)
    exact icScaledDeriv_wedge_zero icPols33 rfl (by rfl) (by rfl)
  have hT2 : icScaledDeriv33 (T6 (T6 DSplit)) = [] := by
    unfold DSplit T6 icScaledDeriv33
    rw [liftJExt_wedgeExt, liftJExt_wedgeExt, liftJExt_wedgeExt, liftJExt_wedgeExt]
    apply icScaledDeriv_wedge_zero icPols33 rfl (by rfl)
    exact icScaledDeriv_wedge_zero icPols33 rfl (by rfl) (by rfl)
  apply @canonicalExt_ext (icScaledDeriv33 DSplitAvg) []
    (canonicalExt_icScaledDeriv icPols33 _) trivial
  intro q
  have hZ : coeffOf q ([] : ExtForm) = 0 := rfl
  rw [hZ]
  unfold DSplitAvg icScaledDeriv33
  rw [coeffOf_icScaledDeriv_addExt, coeffOf_icScaledDeriv_addExt]
  change coeffOf q (icScaledDeriv33 DSplit) + coeffOf q (icScaledDeriv33 (T6 DSplit)) +
    coeffOf q (icScaledDeriv33 (T6 (T6 DSplit))) = 0
  rw [icScaledDeriv33_DSplit_eq, hT1, hT2]
  rfl

private theorem cupPairing6_DSplitAvg_wA : cupPairing6 DSplitAvg wA = 9 := by
  have h0 : cupPairing6 DSplit wA = 3 := rfl
  have hwA : T6 wA = wA := rfl
  have h1 : cupPairing6 (T6 DSplit) wA = 3 := by
    rw [← hwA]; exact (cupPairing6_liftJExt DSplit wA).trans h0
  have h2 : cupPairing6 (T6 (T6 DSplit)) wA = 3 := by
    rw [← hwA]; exact (cupPairing6_liftJExt (T6 DSplit) wA).trans h1
  unfold DSplitAvg
  rw [cupPairing6_add_left, cupPairing6_add_left, h0, h1, h2]
  rfl

private theorem gramExt_DSplitAvg_wA : gramExt DSplitAvg wA = 243 := by
  have h0 : gramExt DSplit wA = 81 := rfl
  have hwA : T6 wA = wA := rfl
  have h1 : gramExt (T6 DSplit) wA = 81 := by
    rw [← hwA]; exact (gramExt_liftJExt DSplit wA).trans h0
  have h2 : gramExt (T6 (T6 DSplit)) wA = 81 := by
    rw [← hwA]; exact (gramExt_liftJExt (T6 DSplit) wA).trans h1
  unfold DSplitAvg
  rw [gramExt_add_left, gramExt_add_left, h0, h1, h2]
  rfl

-- ============================================================================
-- PART V: Thirteen Public Theorems (`Challenge.lean` <-> `Solution.lean`)
-- ============================================================================

/-- Theorem 1 (`924`-Dimensional `Λ^6(Z^12)` & `66`-Dimensional `Λ^2(Z^12)`):
    There are exactly `binom(12, 6) = 924` Plücker 6-masks and `binom(12, 2) = 66` Plücker 2-masks in `0 .. 4095`. -/
theorem plucker6_dim_924_and_plucker2_dim_66 :
    plucker6Masks.length = 924 ∧ plucker2Masks.length = 66 := by
  exact ⟨(Nat.mul_one plucker6Masks.length).symm.trans rfl, rfl⟩

/-- Theorem 2 (Order-3 Eisenstein CM Operator `J_ω`, Scaled Complex Structure `Ĩ_c^2 = -3 I_12`, & Volume Determinants `+1`):
    On all 12 basis coordinates, `T1` agrees with `applyJ1`, satisfies `T1^3 = I` and `T1^2 + T1 + I = 0`,
    `icScaledDeriv33` agrees on `Λ^1(Z^12)` with `applyIc33_1` and satisfies `Ĩ_c^2 = -3 I_12`,
    and both `T6 = Λ^6 J_ω` and `iotaPlusExt = Λ^* ι_+` fix the top volume class `[(4095, 1)]` (`det = +1`). -/
theorem eisenstein_cm_order3_and_scaled_complex_structure_sq_neg3 :
    (∀ i : Nat, i < 12 →
      T1 (basis1 i) = applyJ1 i ∧
      T1 (T1 (T1 (basis1 i))) = basis1 i ∧
      addExt (addExt (T1 (T1 (basis1 i))) (T1 (basis1 i))) (basis1 i) = []) ∧
    (∀ i : Nat, i < 12 →
      icScaledDeriv33 (basis1 i) = applyIc33_1 i ∧
      icScaledDeriv33 (icScaledDeriv33 (basis1 i)) = scaleExt (-3) (basis1 i)) ∧
    T6 [(4095, 1)] = [(4095, 1)] ∧
    iotaPlusExt [(4095, 1)] = [(4095, 1)] := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, rfl, rfl⟩
    | 6 => exact ⟨rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, rfl, rfl⟩
    | 9 => exact ⟨rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, rfl, rfl⟩
    | n + 12 =>
      exfalso
      have h1 := Nat.lt_of_succ_lt_succ hi
      have h2 := Nat.lt_of_succ_lt_succ h1
      have h3 := Nat.lt_of_succ_lt_succ h2
      have h4 := Nat.lt_of_succ_lt_succ h3
      have h5 := Nat.lt_of_succ_lt_succ h4
      have h6 := Nat.lt_of_succ_lt_succ h5
      have h7 := Nat.lt_of_succ_lt_succ h6
      have h8 := Nat.lt_of_succ_lt_succ h7
      exact not_lt_four_of_add_four n h8
  · intro i hi
    match i with
    | 0 => exact ⟨rfl, rfl⟩ | 1 => exact ⟨rfl, rfl⟩ | 2 => exact ⟨rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl⟩ | 4 => exact ⟨rfl, rfl⟩ | 5 => exact ⟨rfl, rfl⟩
    | 6 => exact ⟨rfl, rfl⟩ | 7 => exact ⟨rfl, rfl⟩ | 8 => exact ⟨rfl, rfl⟩
    | 9 => exact ⟨rfl, rfl⟩ | 10 => exact ⟨rfl, rfl⟩ | 11 => exact ⟨rfl, rfl⟩
    | n + 12 =>
      exfalso
      have h1 := Nat.lt_of_succ_lt_succ hi
      have h2 := Nat.lt_of_succ_lt_succ h1
      have h3 := Nat.lt_of_succ_lt_succ h2
      have h4 := Nat.lt_of_succ_lt_succ h3
      have h5 := Nat.lt_of_succ_lt_succ h4
      have h6 := Nat.lt_of_succ_lt_succ h5
      have h7 := Nat.lt_of_succ_lt_succ h6
      have h8 := Nat.lt_of_succ_lt_succ h7
      exact not_lt_four_of_add_four n h8

private theorem int_unit_of_mul_eq_one {k c : Int} (h : k * c = 1) : k = 1 ∨ k = -1 := by
  if hk1 : k = 1 then
    exact Or.inl hk1
  else if hkNeg1 : k = -1 then
    exact Or.inr hkNeg1
  else if hk0 : k = 0 then
    rw [hk0, Int.zero_mul] at h
    exact absurd h (by decide)
  else if hkGt1 : 1 < k then
    if hcPos : 0 < c then
      have hc1 : 1 ≤ c := hcPos
      have hMul : 2 * 1 ≤ k * c := Int.mul_le_mul (by omega) hc1 (by decide) (by omega)
      omega
    else
      have hc0 : c ≤ 0 := by omega
      have hMul : k * c ≤ k * 0 := Int.mul_le_mul_of_nonneg_left hc0 (by omega)
      omega
  else
    have hkLt : k < -1 := by omega
    if hcNeg : c < 0 then
      have hPosK : 2 ≤ -k := by omega
      have hPosC : 1 ≤ -c := by omega
      have hMul : 2 * 1 ≤ (-k) * (-c) := Int.mul_le_mul hPosK hPosC (by decide) (by omega)
      rw [Int.neg_mul_neg] at hMul
      omega
    else
      have hc0 : 0 ≤ c := by omega
      have hMul : (-k) * 0 ≤ (-k) * c := Int.mul_le_mul_of_nonneg_left hc0 (by omega)
      rw [Int.mul_zero, Int.neg_mul] at hMul
      omega

/-- Theorem 3 (Primitive Unimodular Lattice Saturation & Nondegenerate Dual Metrics of `{wA, wB}`):
    `{wA, wB}` has unimodular Plücker projection `[[1, 0], [0, -1]]` on masks `(1365, 1366)`,
    proving `wA` and `wB` are individually primitive (`gcd = 1`) and `W_{Q(ζ_3)} = span_Z(wA, wB)`
    is primitively saturated in `Λ^6(Z^12)`, with positive-definite Gram matrix `243 [[2, 1], [1, 2]]`
    and symmetric topological cup-intersection matrix `9 [[2, 1], [1, 2]]`. -/
theorem weil6_primitive_unimodular_saturation_and_dual_metrics :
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
    cupPairing6 wB wA = 9 := by
  have c1365A : coeffOf 1365 wA = 1 := rfl
  have c1365B : coeffOf 1365 wB = 0 := rfl
  have c1366A : coeffOf 1366 wA = 0 := rfl
  have c1366B : coeffOf 1366 wB = -1 := rfl
  refine ⟨c1365A, c1365B, c1366A, c1366B, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro k u hEq
    have hc := congrArg (coeffOf 1365) hEq
    rw [coeffOf_scaleExt, c1365A] at hc
    exact int_unit_of_mul_eq_one hc
  · intro k u hEq
    have hc := congrArg (coeffOf 1366) hEq
    rw [coeffOf_scaleExt, c1366B] at hc
    have hc' : k * (-coeffOf 1366 u) = 1 := by rw [Int.mul_neg]; omega
    exact int_unit_of_mul_eq_one hc'
  · intro n a b u hEq
    have hA := congrArg (coeffOf 1365) hEq
    rw [coeffOf_scaleExt, coeffOf_addExt, coeffOf_scaleExt, coeffOf_scaleExt,
      c1365A, c1365B] at hA
    have hB := congrArg (coeffOf 1366) hEq
    rw [coeffOf_scaleExt, coeffOf_addExt, coeffOf_scaleExt, coeffOf_scaleExt,
      c1366A, c1366B] at hB
    refine ⟨⟨coeffOf 1365 u, by omega⟩, ⟨-coeffOf 1366 u, ?_⟩⟩
    rw [Int.mul_neg]
    omega

/-- Theorem 4 (Exact Hodge `(3,3)` Bidegree Vanishing, Failure of Wave-18 `T6 = -I` Shortcut, & `ι_+`-Negation):
    `wA` and `wB` are exact Hodge `(3,3)` forms (`icScaledDeriv33 wA = [] ∧ icScaledDeriv33 wB = []`),
    are FIXED by `T6 = Λ^6 J_ω` (`T6 wA = wA`, `T6 wB = wB` since `ζ_3^6 = +1`, refuting `T6 = -I`),
    and lie in the `-1`-eigenspace of the factor-parity involution `iotaPlusExt`. -/
theorem weil6_hodge_33_and_wave18_t6_negation_failure :
    icScaledDeriv33 wA = [] ∧
    icScaledDeriv33 wB = [] ∧
    T6 wA = wA ∧
    T6 wB = wB ∧
    T6 wA ≠ scaleExt (-1) wA ∧
    T6 wB ≠ scaleExt (-1) wB ∧
    iotaPlusExt wA = scaleExt (-1) wA ∧
    iotaPlusExt wB = scaleExt (-1) wB := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · intro hFalse
    have hc := congrArg (coeffOf 1365) hFalse
    have hL : coeffOf 1365 (T6 wA) = 1 := rfl
    have hR : coeffOf 1365 (scaleExt (-1) wA) = -1 := rfl
    rw [hL, hR] at hc
    exact absurd hc (by decide)
  · intro hFalse
    have hc := congrArg (coeffOf 1366) hFalse
    have hL : coeffOf 1366 (T6 wB) = -1 := rfl
    have hR : coeffOf 1366 (scaleExt (-1) wB) = 1 := rfl
    rw [hL, hR] at hc
    exact absurd hc (by decide)

/-- Theorem 5 (Failure of Euclidean `dotExt` Isometry vs. Universal `gramExt` & `cupPairing6` Isometries):
    Wave 18's Euclidean `dotExt` fails `T6`-isometry (`‖fAll6‖^2 = 1` vs `‖T6 fAll6‖^2 = 64`), whereas
    BOTH `T6 = Λ^* J_ω` and `iotaPlusExt = Λ^* ι_+` are universal exterior-wedge homomorphisms preserving
    BOTH `gramExt` (which is symmetric) AND `cupPairing6` across all `ExtForm`s. -/
theorem gram_and_cup_isometries_and_euclidean_dot_failure :
    dotExt fAll6 fAll6 = 1 ∧
    dotExt (T6 fAll6) (T6 fAll6) = 64 ∧
    ¬ (∀ u v : ExtForm, dotExt (T6 u) (T6 v) = dotExt u v) ∧
    (∀ u v : ExtForm, gramExt u v = gramExt v u) ∧
    (∀ u v : ExtForm, gramExt (T6 u) (T6 v) = gramExt u v) ∧
    (∀ u v : ExtForm, cupPairing6 (T6 u) (T6 v) = cupPairing6 u v) ∧
    (∀ u v : ExtForm, T6 (wedgeExt u v) = wedgeExt (T6 u) (T6 v)) ∧
    (∀ u v : ExtForm, gramExt (iotaPlusExt u) (iotaPlusExt v) = gramExt u v) ∧
    (∀ u v : ExtForm, cupPairing6 (iotaPlusExt u) (iotaPlusExt v) = cupPairing6 u v) ∧
    (∀ u v : ExtForm, iotaPlusExt (wedgeExt u v) = wedgeExt (iotaPlusExt u) (iotaPlusExt v)) := by
  refine ⟨rfl, rfl, ?_, gramExt_comm, gramExt_liftJExt, cupPairing6_liftJExt,
    liftJExt_wedgeExt, gramExt_iotaPlusExt, cupPairing6_iotaPlusExt, iotaPlusExt_wedgeExt⟩
  intro hIso
  have h := hIso fAll6 fAll6
  have h1 : dotExt fAll6 fAll6 = 1 := rfl
  have h64 : dotExt (T6 fAll6) (T6 fAll6) = 64 := rfl
  rw [h1, h64] at h
  exact absurd h (by decide)

/-- Theorem 6 (Exact Saturated Rank-18 `Z`-Basis of `NS_{Q(ζ_3)}`):
    All 18 generators `nsEisensteinBasis 0..17` lie in `ker(icScaledDeriv33) ∩ ker(T2 - I) ∩ ker(iotaPlusExt - I)`,
    are `Z`-linearly independent via their `I_{18}` pivot projection, and span the **entire saturated integral kernel**
    `{d ∈ Λ^2(Z^12) : icScaledDeriv33 d = [] ∧ T2 d = d}` (`evalNSEisensteinBasis18 (projectNSEisensteinCoords d) = d`). -/
theorem ns_eisenstein_rank18_saturated_integral_basis :
    (∀ r : Nat, r < 18 →
      icScaledDeriv33 (nsEisensteinBasis r) = [] ∧
      T2 (nsEisensteinBasis r) = nsEisensteinBasis r ∧
      iotaPlusExt (nsEisensteinBasis r) = nsEisensteinBasis r) ∧
    (∀ coeffs : Fin 18 → Int, evalNSEisensteinBasis18 coeffs = [] → ∀ r : Fin 18, coeffs r = 0) ∧
    (∀ d : ExtForm, IsPureCanonical2Form12 d → icScaledDeriv33 d = [] → T2 d = d →
      evalNSEisensteinBasis18 (projectNSEisensteinCoords d) = d) :=
  ⟨nsEisensteinBasis_props, evalNSEisensteinBasis18_lin_indep,
    evalNSEisensteinBasis18_spans_pure2Form⟩

private theorem iotaPlus_fixed_orthogonal_cup {D W : ExtForm}
    (hD : iotaPlusExt D = D) (hW : iotaPlusExt W = scaleExt (-1) W) :
    cupPairing6 D W = 0 := by
  have hIso := cupPairing6_iotaPlusExt D W
  rw [hD, hW, cupPairing6_scale_right] at hIso
  omega

private theorem iotaPlus_fixed_orthogonal_gram {D W : ExtForm}
    (hD : iotaPlusExt D = D) (hW : iotaPlusExt W = scaleExt (-1) W) :
    gramExt D W = 0 := by
  have hIso := gramExt_iotaPlusExt D W
  rw [hD, hW, gramExt_scale_right] at hIso
  omega

private theorem canonicalExt_evalTripleLinComb :
    ∀ triples : List (Int × ExtForm × ExtForm × ExtForm),
      CanonicalExt (evalTripleLinComb triples)
  | [] => trivial
  | (c, d1, d2, d3) :: rest =>
    canonicalExt_addExt (scaleExt c (wedgeExt d1 (wedgeExt d2 d3)))
      (canonicalExt_evalTripleLinComb rest)

/-- Theorem 7 (Universal Dual-Metric Divisor-Triple Orthogonality `Sym^3(NS_{Q(ζ_3)}) ⊥ W_{Q(ζ_3)}`):
    Every `iotaPlusExt`-fixed class, every `Z`-linear combination of `iotaPlusExt`-fixed triples,
    every `Z`-linear combination of arbitrary integral `NS_{Q(ζ_3)}` kernel triples (`0` basis enumeration!),
    and every indexed `nsEisensteinBasis` triple combination is orthogonal to `{wA, wB}` under
    **BOTH** `cupPairing6` AND `gramExt`. -/
theorem universal_dual_metric_divisor_triple_orthogonality :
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
      gramExt (evalNSEisensteinTripleIndexComb idxTriples) wB = 0) := by
  have hwA : iotaPlusExt wA = scaleExt (-1) wA := rfl
  have hwB : iotaPlusExt wB = scaleExt (-1) wB := rfl
  have hOrth : ∀ D : ExtForm, iotaPlusExt D = D →
      cupPairing6 D wA = 0 ∧ cupPairing6 D wB = 0 ∧
      gramExt D wA = 0 ∧ gramExt D wB = 0 := fun D hD =>
    ⟨iotaPlus_fixed_orthogonal_cup hD hwA,
     iotaPlus_fixed_orthogonal_cup hD hwB,
     iotaPlus_fixed_orthogonal_gram hD hwA,
     iotaPlus_fixed_orthogonal_gram hD hwB⟩
  have hTriples : ∀ triples : List (Int × ExtForm × ExtForm × ExtForm),
      (∀ c d1 d2 d3, (c, d1, d2, d3) ∈ triples →
        iotaPlusExt d1 = d1 ∧ iotaPlusExt d2 = d2 ∧ iotaPlusExt d3 = d3) →
      iotaPlusExt (evalTripleLinComb triples) = evalTripleLinComb triples ∧
      cupPairing6 (evalTripleLinComb triples) wA = 0 ∧
      cupPairing6 (evalTripleLinComb triples) wB = 0 ∧
      gramExt (evalTripleLinComb triples) wA = 0 ∧
      gramExt (evalTripleLinComb triples) wB = 0 := by
    intro triples hValid
    have hFixed : iotaPlusExt (evalTripleLinComb triples) = evalTripleLinComb triples := by
      induction triples with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨c, d1, d2, d3⟩
        have hHead := hValid c d1 d2 d3 (List.Mem.head rest)
        have hTail := ih (fun c' e1 e2 e3 hMem => hValid c' e1 e2 e3 (List.Mem.tail _ hMem))
        unfold evalTripleLinComb
        rw [iotaPlusExt_addExt_canonical _ (canonicalExt_evalTripleLinComb rest) hTail,
          iotaPlusExt_scaleExt, iotaPlusExt_wedgeExt, iotaPlusExt_wedgeExt,
          hHead.1, hHead.2.1, hHead.2.2]
    rcases hOrth _ hFixed with ⟨c1, c2, g1, g2⟩
    exact ⟨hFixed, c1, c2, g1, g2⟩
  refine ⟨hOrth, hTriples, ?_, ?_⟩
  · intro nsTriples hNS
    have hIota : ∀ c d1 d2 d3, (c, d1, d2, d3) ∈ nsTriples →
        iotaPlusExt d1 = d1 ∧ iotaPlusExt d2 = d2 ∧ iotaPlusExt d3 = d3 := by
      intro c d1 d2 d3 hMem
      rcases hNS c d1 d2 d3 hMem with ⟨⟨p1, i1, t1⟩, ⟨p2, i2, t2⟩, ⟨p3, i3, t3⟩⟩
      have s1 := evalNSEisensteinBasis18_spans_pure2Form d1 p1 i1 t1
      have s2 := evalNSEisensteinBasis18_spans_pure2Form d2 p2 i2 t2
      have s3 := evalNSEisensteinBasis18_spans_pure2Form d3 p3 i3 t3
      refine ⟨?_, ?_, ?_⟩
      · rw [← s1]; exact iotaPlusExt_nsBasis_fixed (projectNSEisensteinCoords d1)
      · rw [← s2]; exact iotaPlusExt_nsBasis_fixed (projectNSEisensteinCoords d2)
      · rw [← s3]; exact iotaPlusExt_nsBasis_fixed (projectNSEisensteinCoords d3)
    exact (hTriples nsTriples hIota).2
  · intro idxTriples hIdx
    induction idxTriples with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons hd rest ih =>
      rcases hd with ⟨c, r, s, t⟩
      have hB := hIdx c r s t (List.Mem.head rest)
      have hRest := ih (fun c' r' s' t' hMem => hIdx c' r' s' t' (List.Mem.tail _ hMem))
      have hr := (nsEisensteinBasis_props r hB.1).2.2
      have hs := (nsEisensteinBasis_props s hB.2.1).2.2
      have ht := (nsEisensteinBasis_props t hB.2.2).2.2
      have hTermFixed :
          iotaPlusExt (wedgeExt (nsEisensteinBasis r) (wedgeExt (nsEisensteinBasis s) (nsEisensteinBasis t))) =
            wedgeExt (nsEisensteinBasis r) (wedgeExt (nsEisensteinBasis s) (nsEisensteinBasis t)) := by
        rw [iotaPlusExt_wedgeExt, iotaPlusExt_wedgeExt, hr, hs, ht]
      rcases hOrth _ hTermFixed with ⟨cA, cB, gA, gB⟩
      unfold evalNSEisensteinTripleIndexComb
      rw [cupPairing6_add_left, cupPairing6_add_left,
        cupPairing6_scale_left, cupPairing6_scale_left,
        gramExt_add_left, gramExt_add_left,
        gramExt_scale_left, gramExt_scale_left,
        cA, cB, gA, gB, hRest.1, hRest.2.1, hRest.2.2.1, hRest.2.2.2]
      exact ⟨by simp, by simp, by simp, by simp⟩

/-- Theorem 8 (Split-CM Correspondence Divisor & `T6`-Fixed Non-Orthogonality Counterwitness):
    Split-CM divisors `dSplit1, dSplit2, dSplit3 ∈ NS(E_{Q(ζ_3)}^6) \ NS_{Q(ζ_3)}` are pure Hodge `(1,1)`
    satisfying `T2^2 d + T2 d + d = []` (`T2 d ≠ d`); their triple product `DSplit` is Hodge `(3,3)` with
    `cup(DSplit, wA..wB) = (3, 6)` and `gram(DSplit, wA..wB) = (81, 162)`; and its `T6`-trace `DSplitAvg`
    is **both Hodge `(3,3)` AND `T6`-fixed** yet satisfies `cup(DSplitAvg, wA) = 9 ≠ 0` and `gram(DSplitAvg, wA) = 243 ≠ 0`. -/
theorem split_cm_divisor_and_t6_fixed_non_orthogonality_counterwitness :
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
    gramExt DSplitAvg wA = 243 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, icScaledDeriv33_DSplit_eq, rfl, rfl, rfl, rfl,
    icScaledDeriv33_DSplitAvg_eq, T6_DSplitAvg_eq, cupPairing6_DSplitAvg_wA, gramExt_DSplitAvg_wA⟩
  intro hEq
  have hc := congrArg (coeffOf 65) hEq
  have hL : coeffOf 65 (T2 dSplit1) = 0 := rfl
  have hR : coeffOf 65 dSplit1 = 1 := rfl
  rw [hL, hR] at hc
  exact absurd hc (by decide)

/-- Theorem 9 (Universal Hodge `(3,3)` Holomorphicity of All `M ∈ M_3(Z[ω])` Graph Threefolds & Conjugation Necessity):
    (i) Every `3 × 3` Eisenstein matrix `M : EisensteinMat3` (`M ∈ M_3(Z[ω])`) defines a pure Hodge `(3,3)`
    algebraic 6-cycle `[Γ(M)]` (`icScaledDeriv33 (eisensteinMatrixGraphClass M) = []`);
    (ii) diagonal matrices `diag(a, b, c)` coincide with `eisensteinDiagGraphClass`, so all `6^3 = 216`
    Eisenstein-unit diagonal graphs (`u, v, w : Fin 6`) and primitive coupled non-diagonal `M_coupled`
    (`coeffOf 63 [Γ(M_coupled)] = 1`) are pure Hodge `(3,3)`; whereas
    (iii) omitting Eisenstein conjugation `τ` (`naiveUnconjugatedGraph2`) fails Hodge `(1,1)`! -/
theorem eisenstein_matrix_and_216_unit_graph_threefolds_are_hodge_33 :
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
    icScaledDeriv33 naiveUnconjugatedGraph2 ≠ [] := by
  refine ⟨icScaledDeriv33_eisensteinMatrixGraphClass, eisensteinMatrixGraphClass_diag_eq,
    ?_, coeffOf_63_eisensteinMatrixGraphClass M_coupled,
    icScaledDeriv33_eisensteinMatrixGraphClass M_coupled, ?_⟩
  · intro u v w
    change icScaledDeriv33 (eisensteinDiagGraphClass (eisensteinUnit6 u).1 (eisensteinUnit6 u).2
      (eisensteinUnit6 v).1 (eisensteinUnit6 v).2 (eisensteinUnit6 w).1 (eisensteinUnit6 w).2) = []
    rw [← eisensteinMatrixGraphClass_diag_eq]
    exact icScaledDeriv33_eisensteinMatrixGraphClass _
  · intro hFalse
    have hc := congrArg (coeffOf 65) hFalse
    have hL : coeffOf 65 (icScaledDeriv33 naiveUnconjugatedGraph2) = 4 := rfl
    rw [hL] at hc
    exact absurd hc (by decide)

/-- Theorem 10 (Signed Eisenstein Graph Abelian Threefold Polarization Realizing `8 • wA` and `8 • wB`):
    All `3 × 6 = 18` factor-projection-cancelled graph differences `D_u = [Γ_u] - [Γ_{-u}]` (`j : Fin 3`,
    `u : Fin 6`) are pure Hodge `(1,1)` and `ι_+`-odd (`iotaPlusExt D_u = -D_u`), and the signed `Δ(a,b,c)`
    cycles `eisensteinWeilACycle` and `eisensteinWeilBCycle` realize `8 • wA` and `8 • wB`. -/
theorem signed_eisenstein_graph_polarization_realizes_8_wA_and_8_wB :
    (∀ (j : Fin 3) (u : Fin 6),
      let a := eisensteinUnit6 u
      icScaledDeriv33 (eisensteinFactorGraphDiff j.val (j.val + 3) a.1 a.2) = [] ∧
      iotaPlusExt (eisensteinFactorGraphDiff j.val (j.val + 3) a.1 a.2) =
        scaleExt (-1) (eisensteinFactorGraphDiff j.val (j.val + 3) a.1 a.2)) ∧
    eisensteinWeilACycle = scaleExt 8 wA ∧
    eisensteinWeilBCycle = scaleExt 8 wB := by
  refine ⟨?_, rfl, rfl⟩
  intro j u
  change icScaledDeriv33 (eisensteinFactorGraphDiff j.val (j.val + 3)
      (eisensteinUnit6 u).1 (eisensteinUnit6 u).2) = [] ∧
    iotaPlusExt (eisensteinFactorGraphDiff j.val (j.val + 3)
      (eisensteinUnit6 u).1 (eisensteinUnit6 u).2) =
      scaleExt (-1) (eisensteinFactorGraphDiff j.val (j.val + 3)
        (eisensteinUnit6 u).1 (eisensteinUnit6 u).2)
  rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

private theorem gramDualA_deltaBasis8_div8 (idx : Nat) :
    ∃ k : Int, gramExt (eisensteinDeltaBasis8 idx) dualGramWitnessA = 8 * k := by
  have h0 : gramExt (eisensteinDeltaBasis8 0) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 0) dualGramWitnessA) / 8) := rfl
  have h1 : gramExt (eisensteinDeltaBasis8 1) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 1) dualGramWitnessA) / 8) := rfl
  have h2 : gramExt (eisensteinDeltaBasis8 2) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 2) dualGramWitnessA) / 8) := rfl
  have h3 : gramExt (eisensteinDeltaBasis8 3) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 3) dualGramWitnessA) / 8) := rfl
  have h4 : gramExt (eisensteinDeltaBasis8 4) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 4) dualGramWitnessA) / 8) := rfl
  have h5 : gramExt (eisensteinDeltaBasis8 5) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 5) dualGramWitnessA) / 8) := rfl
  have h6 : gramExt (eisensteinDeltaBasis8 6) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 6) dualGramWitnessA) / 8) := rfl
  have h7 : gramExt (eisensteinDeltaBasis8 7) dualGramWitnessA = 8 * ((gramExt (eisensteinDeltaBasis8 7) dualGramWitnessA) / 8) := rfl
  match idx with
  | 0 => exact ⟨_, h0⟩ | 1 => exact ⟨_, h1⟩ | 2 => exact ⟨_, h2⟩ | 3 => exact ⟨_, h3⟩
  | 4 => exact ⟨_, h4⟩ | 5 => exact ⟨_, h5⟩ | 6 => exact ⟨_, h6⟩ | 7 => exact ⟨_, h7⟩
  | _ + 8 => exact ⟨0, rfl⟩

private theorem gramDualB_deltaBasis8_div8 (idx : Nat) :
    ∃ k : Int, gramExt (eisensteinDeltaBasis8 idx) dualGramWitnessB = 8 * k := by
  have h0 : gramExt (eisensteinDeltaBasis8 0) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 0) dualGramWitnessB) / 8) := rfl
  have h1 : gramExt (eisensteinDeltaBasis8 1) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 1) dualGramWitnessB) / 8) := rfl
  have h2 : gramExt (eisensteinDeltaBasis8 2) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 2) dualGramWitnessB) / 8) := rfl
  have h3 : gramExt (eisensteinDeltaBasis8 3) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 3) dualGramWitnessB) / 8) := rfl
  have h4 : gramExt (eisensteinDeltaBasis8 4) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 4) dualGramWitnessB) / 8) := rfl
  have h5 : gramExt (eisensteinDeltaBasis8 5) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 5) dualGramWitnessB) / 8) := rfl
  have h6 : gramExt (eisensteinDeltaBasis8 6) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 6) dualGramWitnessB) / 8) := rfl
  have h7 : gramExt (eisensteinDeltaBasis8 7) dualGramWitnessB = 8 * ((gramExt (eisensteinDeltaBasis8 7) dualGramWitnessB) / 8) := rfl
  match idx with
  | 0 => exact ⟨_, h0⟩ | 1 => exact ⟨_, h1⟩ | 2 => exact ⟨_, h2⟩ | 3 => exact ⟨_, h3⟩
  | 4 => exact ⟨_, h4⟩ | 5 => exact ⟨_, h5⟩ | 6 => exact ⟨_, h6⟩ | 7 => exact ⟨_, h7⟩
  | _ + 8 => exact ⟨0, rfl⟩

/-- Theorem 11 (Dual-Metric Modular Integral Non-Saturation `Alg_Z^sub ⊊ Hdg_Z` vs. `Alg_Q^sub = Hdg_Q`):
    `L_Δ` spans `W_{Q(ζ_3)}` rationally (`8 • wA, 8 • wB ∈ L_Δ`), yet under BOTH `cupPairing6` (with
    `dualCupWitnessA`, `dualCupWitnessB`) and `gramExt` (with `dualGramWitnessA`, `dualGramWitnessB`),
    every `D + Z` with `iotaPlusExt D = D` (including all `D ∈ Sym^3(NS_{Q(ζ_3)})`) and `Z ∈ L_Δ` has
    pairings divisible by `8`, whereas `cup(wA, e_2730) = -1`, `cup(wB, e_2729) = -1`,
    `gram(wA, e_1365) = -27`, and `gram(wB, e_1366) = 27`, so neither `wA` nor `wB` (nor any odd multiple)
    lies in `Sym^3(NS_{Q(ζ_3)}) + L_Δ`! -/
theorem modular_dual_functional_integral_nonsaturation :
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
        addExt D (evalEisensteinDeltaComb z) ≠ scaleExt (2 * k + 1) wB)) := by
  have hSpan : ∃ zA zB : List (Int × Nat),
      evalEisensteinDeltaComb zA = scaleExt 8 wA ∧
      evalEisensteinDeltaComb zB = scaleExt 8 wB :=
    ⟨zACoeffs, zBCoeffs, rfl, rfl⟩
  have hcA : cupPairing6 wA dualCupWitnessA = -1 := rfl
  have hcB : cupPairing6 wB dualCupWitnessB = -1 := rfl
  have hgA : gramExt wA dualGramWitnessA = -27 := rfl
  have hgB : gramExt wB dualGramWitnessB = 27 := rfl
  have hAntiCA : iotaPlusExt dualCupWitnessA = scaleExt (-1) dualCupWitnessA := rfl
  have hAntiCB : iotaPlusExt dualCupWitnessB = scaleExt (-1) dualCupWitnessB := rfl
  have hAntiGA : iotaPlusExt dualGramWitnessA = scaleExt (-1) dualGramWitnessA := rfl
  have hAntiGB : iotaPlusExt dualGramWitnessB = scaleExt (-1) dualGramWitnessB := rfl
  have hDivZ : ∀ z : List (Int × Nat),
      (∃ k1 : Int, cupPairing6 (evalEisensteinDeltaComb z) dualCupWitnessA = 8 * k1) ∧
      (∃ k2 : Int, cupPairing6 (evalEisensteinDeltaComb z) dualCupWitnessB = 8 * k2) ∧
      (∃ k3 : Int, gramExt (evalEisensteinDeltaComb z) dualGramWitnessA = 8 * k3) ∧
      (∃ k4 : Int, gramExt (evalEisensteinDeltaComb z) dualGramWitnessB = 8 * k4) := by
    intro z
    induction z with
    | nil => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    | cons hd rest ih =>
      rcases hd with ⟨c, idx⟩
      rcases ih with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩, ⟨r4, hr4⟩⟩
      have u1 : ∃ b1 : Int, cupPairing6 (eisensteinDeltaBasis8 idx) dualCupWitnessA = 8 * b1 := by
        have h : cupPairing6 (eisensteinDeltaBasis8 idx) dualCupWitnessA =
            8 * (cupPairing6 (eisensteinDeltaBasis8 idx) dualCupWitnessA / 8) := by
          match idx with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
          | _ + 8 => rfl
        exact ⟨_, h⟩
      have u2 : ∃ b2 : Int, cupPairing6 (eisensteinDeltaBasis8 idx) dualCupWitnessB = 8 * b2 := by
        have h : cupPairing6 (eisensteinDeltaBasis8 idx) dualCupWitnessB =
            8 * (cupPairing6 (eisensteinDeltaBasis8 idx) dualCupWitnessB / 8) := by
          match idx with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
          | _ + 8 => rfl
        exact ⟨_, h⟩
      obtain ⟨b1, hb1⟩ := u1
      obtain ⟨b2, hb2⟩ := u2
      obtain ⟨b3, hb3⟩ := gramDualA_deltaBasis8_div8 idx
      obtain ⟨b4, hb4⟩ := gramDualB_deltaBasis8_div8 idx
      refine ⟨⟨c * b1 + r1, ?_⟩, ⟨c * b2 + r2, ?_⟩, ⟨c * b3 + r3, ?_⟩, ⟨c * b4 + r4, ?_⟩⟩
      · simp only [evalEisensteinDeltaComb, cupPairing6_add_left, cupPairing6_scale_left, hb1, hr1]
        have hm : c * (8 * b1) = 8 * (c * b1) := by ac_rfl
        rw [hm]; omega
      · simp only [evalEisensteinDeltaComb, cupPairing6_add_left, cupPairing6_scale_left, hb2, hr2]
        have hm : c * (8 * b2) = 8 * (c * b2) := by ac_rfl
        rw [hm]; omega
      · simp only [evalEisensteinDeltaComb, gramExt_add_left, gramExt_scale_left, hb3, hr3]
        have hm : c * (8 * b3) = 8 * (c * b3) := by ac_rfl
        rw [hm]; omega
      · simp only [evalEisensteinDeltaComb, gramExt_add_left, gramExt_scale_left, hb4, hr4]
        have hm : c * (8 * b4) = 8 * (c * b4) := by ac_rfl
        rw [hm]; omega
  refine ⟨hSpan, hcA, hcB, hgA, hgB, ?_⟩
  intro D z hD
  have zCA := iotaPlus_fixed_orthogonal_cup hD hAntiCA
  have zCB := iotaPlus_fixed_orthogonal_cup hD hAntiCB
  have zGA := iotaPlus_fixed_orthogonal_gram hD hAntiGA
  have zGB := iotaPlus_fixed_orthogonal_gram hD hAntiGB
  rcases hDivZ z with ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, ⟨k4, hk4⟩⟩
  have e1 : cupPairing6 (addExt D (evalEisensteinDeltaComb z)) dualCupWitnessA = 8 * k1 := by
    rw [cupPairing6_add_left, zCA, hk1, Int.zero_add]
  have e2 : cupPairing6 (addExt D (evalEisensteinDeltaComb z)) dualCupWitnessB = 8 * k2 := by
    rw [cupPairing6_add_left, zCB, hk2, Int.zero_add]
  have e3 : gramExt (addExt D (evalEisensteinDeltaComb z)) dualGramWitnessA = 8 * k3 := by
    rw [gramExt_add_left, zGA, hk3, Int.zero_add]
  have e4 : gramExt (addExt D (evalEisensteinDeltaComb z)) dualGramWitnessB = 8 * k4 := by
    rw [gramExt_add_left, zGB, hk4, Int.zero_add]
  refine ⟨⟨k1, e1⟩, ⟨k2, e2⟩, ⟨k3, e3⟩, ⟨k4, e4⟩, ?_, ?_, ?_⟩
  · intro hEq
    rw [hEq, hcA] at e1
    omega
  · intro hEq
    rw [hEq, hcB] at e2
    omega
  · intro k
    refine ⟨?_, ?_⟩
    · intro hEq
      have hPair := e1
      rw [hEq, cupPairing6_scale_left, hcA] at hPair
      omega
    · intro hEq
      have hPair := e2
      rw [hEq, cupPairing6_scale_left, hcB] at hPair
      omega

/-- Theorem 12 (Negative Mutation Rejection — Unbalanced Signatures `(5,1)` and `(4,2)` Fail Hodge `(3,3)`):
    Under signature `(5,1)`, `D_{Ĩ_c}^2(wA) = -48 • wA` and `D_{Ĩ_c}^2(wB) = -48 • wB` (`D_{Ĩ_c} ≠ 0`);
    under signature `(4,2)`, `D_{Ĩ_c}^2(wA) = -12 • wA` and `D_{Ĩ_c}^2(wB) = -12 • wB` (`D_{Ĩ_c} ≠ 0`). -/
theorem mutant_signatures_5_1_and_4_2_fail_hodge_3_3_rejected :
    icScaledDeriv51 wA ≠ [] ∧
    icScaledDeriv51 wB ≠ [] ∧
    icScaledDeriv51 (icScaledDeriv51 wA) = scaleExt (-48) wA ∧
    icScaledDeriv51 (icScaledDeriv51 wB) = scaleExt (-48) wB ∧
    icScaledDeriv42 wA ≠ [] ∧
    icScaledDeriv42 wB ≠ [] ∧
    icScaledDeriv42 (icScaledDeriv42 wA) = scaleExt (-12) wA ∧
    icScaledDeriv42 (icScaledDeriv42 wB) = scaleExt (-12) wB := by
  have h51A : icScaledDeriv51 (icScaledDeriv51 wA) = scaleExt (-48) wA := rfl
  have h51B : icScaledDeriv51 (icScaledDeriv51 wB) = scaleExt (-48) wB := rfl
  have h42A : icScaledDeriv42 (icScaledDeriv42 wA) = scaleExt (-12) wA := rfl
  have h42B : icScaledDeriv42 (icScaledDeriv42 wB) = scaleExt (-12) wB := rfl
  refine ⟨?_, ?_, h51A, h51B, ?_, ?_, h42A, h42B⟩
  · intro h0
    rw [h0] at h51A
    have hc := congrArg (coeffOf 1365) h51A
    have hR : coeffOf 1365 (scaleExt (-48) wA) = -48 := rfl
    rw [hR] at hc
    exact absurd hc (by decide)
  · intro h0
    rw [h0] at h51B
    have hc := congrArg (coeffOf 1366) h51B
    have hR : coeffOf 1366 (scaleExt (-48) wB) = 48 := rfl
    rw [hR] at hc
    exact absurd hc (by decide)
  · intro h0
    rw [h0] at h42A
    have hc := congrArg (coeffOf 1365) h42A
    have hR : coeffOf 1365 (scaleExt (-12) wA) = -12 := rfl
    rw [hR] at hc
    exact absurd hc (by decide)
  · intro h0
    rw [h0] at h42B
    have hc := congrArg (coeffOf 1366) h42B
    have hR : coeffOf 1366 (scaleExt (-12) wB) = 12 := rfl
    rw [hR] at hc
    exact absurd hc (by decide)

/-- Theorem 13 (Negative Mutation Rejection — `T6`-Invariance Shortcut & Dropping `J_ω`-Invariance Both Fail):
    Refutes (i) the Wave-18 carry-over claim that `T6 D = D` forces orthogonality to `wA` (even among Hodge `(3,3)`
    divisor-cycle sums, refuted by `DSplitAvg`), and (ii) the claim that arbitrary Hodge `(1,1)` divisor triples
    (`icScaledDeriv33 d_i = []` without `T2 d_i = d_i`) are orthogonal to `wA` under `cupPairing6` or `gramExt`. -/
theorem mutant_t6_invariance_or_dropping_cm_fails_orthogonality_rejected :
    ¬ (∀ D : ExtForm, icScaledDeriv33 D = [] → T6 D = D → cupPairing6 D wA = 0) ∧
    ¬ (∀ D : ExtForm, icScaledDeriv33 D = [] → T6 D = D → gramExt D wA = 0) ∧
    ¬ (∀ d1 d2 d3 : ExtForm,
        icScaledDeriv33 d1 = [] → icScaledDeriv33 d2 = [] → icScaledDeriv33 d3 = [] →
        cupPairing6 (wedgeExt d1 (wedgeExt d2 d3)) wA = 0) ∧
    ¬ (∀ d1 d2 d3 : ExtForm,
        icScaledDeriv33 d1 = [] → icScaledDeriv33 d2 = [] → icScaledDeriv33 d3 = [] →
        gramExt (wedgeExt d1 (wedgeExt d2 d3)) wA = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hFalse
    have h0 := hFalse DSplitAvg icScaledDeriv33_DSplitAvg_eq T6_DSplitAvg_eq
    have h9 := cupPairing6_DSplitAvg_wA
    rw [h9] at h0
    exact absurd h0 (by decide)
  · intro hFalse
    have h0 := hFalse DSplitAvg icScaledDeriv33_DSplitAvg_eq T6_DSplitAvg_eq
    have h243 := gramExt_DSplitAvg_wA
    rw [h243] at h0
    exact absurd h0 (by decide)
  · intro hFalse
    have h0 := hFalse dSplit1 dSplit2 dSplit3 rfl rfl rfl
    have h3 : cupPairing6 DSplit wA = 3 := rfl
    unfold DSplit at h3
    rw [h0] at h3
    exact absurd h3 (by decide)
  · intro hFalse
    have h0 := hFalse dSplit1 dSplit2 dSplit3 rfl rfl rfl
    have h81 : gramExt DSplit wA = 81 := rfl
    unfold DSplit at h81
    rw [h0] at h81
    exact absurd h81 (by decide)

end EisensteinWeilSixfoldSpec
