/-
  Challenge.lean — Worker 20C (`w20c_formal_eisenstein_weil_sixfold`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Specification (`0 Nat subtraction`):
    1. Exact 924-Dimensional Exterior Cohomology `Λ^6(Z^12)` of Signature-`(3,3)` Eisenstein-CM
       Weil Abelian Sixfolds (`A = E_{Q(ζ_3)}^6`), Order-3 Operator `J_ω = [[0, -1], [1, -1]]`
       (`J_ω^2 + J_ω + I = 0`, `J_ω^3 = I`, `det J_ω = +1`), Signature-`(3,3)` Scaled Integer
       Complex Structure `Ĩ_c = (I + 2 J_ω)_+ ⊕ -(I + 2 J_ω)_-` (`Ĩ_c^2 = -3 I_12`), and
       Primitive Unimodularly-Saturated Weil `(3,3)` 6-Forms `{wA, wB}` from
       `⋀_{b=0}^5 (e_b - ω f_b) = wA + ω wB`.
    2. Explicit Failure of Wave-18 Gaussian Shortcuts on Eisenstein Sixfolds:
       (a) `T6 wA = wA` and `T6 wB = wB` (`ζ_3^6 = +1`, so `T6 = -I` FAILS!), and
       (b) Euclidean `dotExt` Isometry FAILS (`‖fAll6‖_dot^2 = 1` vs `‖T6 fAll6‖_dot^2 = 64`),
           Replaced by Dual Exact Isometries: the Eisenstein Hermitian Gram Metric `gramExt`
           (`G_2 = [[2, -1], [-1, 2]]`) and Topological Intersection Cup Product `cupPairing6`
           (`Λ^6 × Λ^6 → Λ^12(Z^12) ≅ Z`).
    3. Exact Saturated Rank-18 `Z`-Basis of `NS_{Q(ζ_3)} = ker(D_{Ĩ_c}) ∩ ker(T2 - I)` (`9 + 9 = 18`
       with `18 × 18` Identity Pivot Projection) & Universal Dual-Metric Orthogonality
       `Sym^3(NS_{Q(ζ_3)}) ⊥ W_{Q(ζ_3)}` Under BOTH `cupPairing6` and `gramExt` via Factor-Parity
       Involution `ι_+ = (-I_{Z^6_+}) ⊕ (+I_{Z^6_-})` (`det ι_+ = +1`), Plus Split-CM & `T6`-Fixed
       Divisor Non-Orthogonality Counterwitnesses (`DSplit`, `DSplitAvg`).
    4. Universal Holomorphicity (`D_{Ĩ_c}[Γ(M)] = 0`) of Codimension-3 Eisenstein Matrix Graph
       Abelian Threefolds `Γ(M) ⊂ Z^12` Across ALL `M ∈ M_3(Z[ω])` (Via `Z`-Linear Conjugation on
       `Z^6_-`, Including All `6^3 = 216` Unit Graphs and Coupled Non-Diagonal `M_coupled`),
       Signed Cycle Realization of `8 • wA` and `8 • wB`, and Dual-Metric Modular Non-Saturation
       (`Alg_Z^sub ⊊ Hdg_Z` while `Alg_Q^sub = Hdg_Q`).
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
-- PART V: Thirteen Public Theorems (`Challenge.lean` <-> `Solution.lean`)
-- ============================================================================

/-- Theorem 1 (`924`-Dimensional `Λ^6(Z^12)` & `66`-Dimensional `Λ^2(Z^12)`):
    There are exactly `binom(12, 6) = 924` Plücker 6-masks and `binom(12, 2) = 66` Plücker 2-masks in `0 .. 4095`. -/
theorem plucker6_dim_924_and_plucker2_dim_66 :
    plucker6Masks.length = 924 ∧ plucker2Masks.length = 66 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
      evalNSEisensteinBasis18 (projectNSEisensteinCoords d) = d) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end EisensteinWeilSixfoldSpec
