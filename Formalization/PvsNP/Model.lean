import Lean

set_option warningAsError true

namespace QuaternionPNP

-- Four integral coordinates, with Hamilton multiplication.
structure Quaternion where
  r : Int
  i : Int
  j : Int
  k : Int
deriving Repr, DecidableEq

def qzero : Quaternion := ⟨0, 0, 0, 0⟩
def qone : Quaternion := ⟨1, 0, 0, 0⟩
def qi : Quaternion := ⟨0, 1, 0, 0⟩
def qj : Quaternion := ⟨0, 0, 1, 0⟩
def qk : Quaternion := ⟨0, 0, 0, 1⟩

def qadd (p q : Quaternion) : Quaternion :=
  ⟨p.r + q.r, p.i + q.i, p.j + q.j, p.k + q.k⟩

def qmul (p q : Quaternion) : Quaternion :=
  ⟨p.r*q.r - p.i*q.i - p.j*q.j - p.k*q.k,
   p.r*q.i + p.i*q.r + p.j*q.k - p.k*q.j,
   p.r*q.j - p.i*q.k + p.j*q.r + p.k*q.i,
   p.r*q.k + p.i*q.j - p.j*q.i + p.k*q.r⟩

def qscale (n : Int) (q : Quaternion) : Quaternion :=
  ⟨n*q.r, n*q.i, n*q.j, n*q.k⟩

def qpow (q : Quaternion) : Nat → Quaternion
  | 0 => qone
  | n+1 => qmul q (qpow q n)

theorem hamilton_i_squared : qmul qi qi = ⟨-1, 0, 0, 0⟩ := by decide
theorem hamilton_ij : qmul qi qj = qk := by decide
theorem hamilton_ji : qmul qj qi = qscale (-1) qk := by decide

-- Interpret A is B or C as A = (B OR C).
def bit (b : Bool) : Int := if b then 1 else 0

def paperN (a b c : Bool) : Int := bit a - bit b + bit c

def decision (a b c : Bool) : Bool := a == (b || c)

structure Decision where
  a : Nat
  b : Nat
  c : Nat
deriving Repr

def Decision.eval (d : Decision) (v : Nat → Bool) : Bool :=
  decision (v d.a) (v d.b) (v d.c)

def Decision.indexValue (d : Decision) (v : Nat → Bool) : Int :=
  paperN (v d.a) (v d.b) (v d.c)

def conjunction (ds : List Decision) (v : Nat → Bool) : Bool :=
  ds.all (fun d => d.eval v)

-- Keep the proposed fractional power symbolic: no root branch or
-- coefficient-extraction semantics have been supplied yet.
structure KExpression where
  a : Nat
  b : Nat
  c : Nat
deriving Repr

def encodeK (d : Decision) : KExpression := ⟨d.a, d.b, d.c⟩

def encodeConjunction (ds : List Decision) : List KExpression :=
  ds.map encodeK

-- The scalar interpretation of n can be inspected independently.
theorem index_zero_valid : paperN false false false = 0 ∧
    decision false false false = true := by decide

theorem index_zero_invalid : paperN false true true = 0 ∧
    decision false true true = false := by decide

-- Positional polynomial with coefficients in integral quaternions.
-- List order: constant coefficient first.
def evalPolynomial (x : Quaternion) : List Quaternion → Quaternion
  | [] => qzero
  | c :: cs => qadd c (qmul x (evalPolynomial x cs))

def derivativeFrom (n : Nat) : List Quaternion → List Quaternion
  | [] => []
  | c :: cs => qscale (Int.ofNat n) c :: derivativeFrom (n+1) cs

def derivative : List Quaternion → List Quaternion
  | [] => []
  | _ :: cs => derivativeFrom 1 cs

def coordinateMatrix (cs : List Quaternion) : List (List Int) :=
  cs.map (fun q => [q.r, q.i, q.j, q.k])

theorem derivative_linear (a b : Quaternion) :
    derivative [a,b] = [qscale 1 b] := rfl

theorem derivative_quadratic (a b c : Quaternion) :
    derivative [a,b,c] = [qscale 1 b,qscale 2 c] := rfl

-- Ordinary CNF semantics, independent of the proposed encoding.
structure Literal where
  variable : Nat
  positive : Bool
deriving Repr

abbrev CNF := List (List Literal)

def Literal.eval (l : Literal) (v : Nat → Bool) : Bool :=
  if l.positive then v l.variable else !(v l.variable)

def evalCNF (f : CNF) (v : Nat → Bool) : Bool :=
  f.all (fun clause => clause.any (fun l => l.eval v))

def Satisfiable (f : CNF) : Prop :=
  ∃ v : Nat → Bool, evalCNF f v = true

def CorrectSAT (solve : CNF → Bool) : Prop :=
  ∀ f, solve f = true ↔ Satisfiable f

-- These are goal specifications, not proven complexity results.
-- A later implementation must connect its actual bit-level execution
-- to the cost function; an arbitrary cost function proves nothing.
def PolynomialBound (cost : Nat → Nat) : Prop :=
  ∃ C k : Nat, 0 < C ∧ ∀ n, cost n ≤ C * (n+1)^k

def LogBound (cost : Nat → Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ n, cost n ≤ C * (Nat.log2 (n+1) + 1)

#print axioms hamilton_i_squared
#print axioms hamilton_ij
#print axioms hamilton_ji
#print axioms index_zero_valid
#print axioms index_zero_invalid
#print axioms derivative_linear
#print axioms derivative_quadratic

end QuaternionPNP
