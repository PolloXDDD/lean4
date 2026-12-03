# Quaternion P versus NP — formalization experiment

Source: the P versus NP section of *Resolution of All Millennium Problems*, dated 2026-08-20.

This is a first formalization pass, not a proof of P = NP. The upstream Lean compiler is left unmodified.

## Translation decisions

- A, B and C are Boolean variables; “A is B or C” is interpreted as equality with Boolean disjunction.
- The expression A-B+C is represented both by the symbolic variable triple and by its integer value under an assignment.
- The fractional-power expression is retained symbolically. Its domain, root choice, treatment of zero and derivative with respect to a coefficient are not yet specified by an executable definition.
- The positional sum is modeled provisionally as a polynomial over integral Hamilton quaternions. Its formal derivative and coordinate matrix are defined. This is not yet a proof that the polynomial encodes the decisions.
- CNF satisfiability and solver correctness are defined independently of the quaternion encoding. The polynomial and logarithmic bounds are goal specifications, not evidence of running time.

## Open proof obligations

1. Define the fractional-power encoding and its domain for all input decisions.
2. Define coefficient differentiation and a total matrix decoder for the proposed algorithm.
3. Prove equivalence with ordinary satisfiability, including unsatisfiable inputs and all variable-sharing patterns.
4. Specify a finite bit representation, actual execution model and bit-cost bound. Prove that the implementation realizes that model.
5. Connect a polynomial-time SAT decider to standard P and NP via an appropriate completeness theorem.

No admitted claims are introduced. The two concrete scalar-index examples are checked separately; they do not decide the full symbolic construction.

## Verify with the fork's compiler

From repository root:

```sh
cmake --preset release
cmake --build build/release --target stage1 --parallel 4
build/release/stage1/bin/lean Formalization/PvsNP/Model.lean
```

The last command checks the current lemmas and prints their axiom dependencies. A green check does not certify the unproved obligations.
