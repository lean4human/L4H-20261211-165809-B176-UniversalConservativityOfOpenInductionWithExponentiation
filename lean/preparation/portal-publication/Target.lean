import Mathlib

def wishpool_target_prop : Prop :=
  -- Polynomials are sums of monomials, each a list of variable indices.
  -- Formulas are disjunctions of conjunctions of signed atoms.
  let Polynomial := List (List ℕ)
  let Atom := Bool × (Polynomial × Polynomial)
  let Formula := List (List (Bool × Atom))
  let polynomialValue {M : Type} (zero one : M) (add mul : M → M → M)
      (assignment : ℕ → M) (polynomial : Polynomial) : M :=
    polynomial.foldr
      (fun monomial sum =>
        add (monomial.foldr (fun index product => mul (assignment index) product) one) sum)
      zero
  let atomValue {M : Type} (zero one : M) (add mul : M → M → M) (le : M → M → Prop)
      (assignment : ℕ → M) (atom : Atom) : Prop :=
    let left := polynomialValue zero one add mul assignment atom.2.1
    let right := polynomialValue zero one add mul assignment atom.2.2
    if atom.1 then le left right else left = right
  let formulaValue {M : Type} (zero one : M) (add mul : M → M → M) (le : M → M → Prop)
      (assignment : ℕ → M) (formula : Formula) : Prop :=
    ∃ clause ∈ formula, ∀ literal ∈ clause,
      let truth := atomValue zero one add mul le assignment literal.2
      if literal.1 then truth else ¬ truth
  let strict {M : Type} (le : M → M → Prop) (x y : M) : Prop :=
    le x y ∧ ¬ le y x
  let modelsDOSR {M : Type} (zero one : M) (add mul : M → M → M)
      (le : M → M → Prop) : Prop :=
    (∀ x y z, add x (add y z) = add (add x y) z) ∧
    (∀ x y, add x y = add y x) ∧
    (∀ x, add x zero = x) ∧
    (∀ x y z, mul x (mul y z) = mul (mul x y) z) ∧
    (∀ x y, mul x y = mul y x) ∧
    (∀ x, mul x one = x) ∧
    (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) ∧
    (∀ x, le x x) ∧
    (∀ x y, le x y ∧ le y x → x = y) ∧
    (∀ x y z, le x y ∧ le y z → le x z) ∧
    (∀ x y, le x y ∨ le y x) ∧
    (∀ x y z, strict le x y → strict le (add x z) (add y z)) ∧
    (∀ x y z, strict le x y ∧ strict le zero z → strict le (mul x z) (mul y z)) ∧
    strict le zero one ∧
    (∀ x, x = zero ∨ le one x) ∧
    (∀ x y, le x y ↔ ∃ z, add x z = y)
  let modelsIOpen {M : Type} (zero one : M) (add mul : M → M → M)
      (le : M → M → Prop) : Prop :=
    modelsDOSR zero one add mul le ∧
    ∀ (formula : Formula) (params : ℕ → M),
      let holds (x : M) : Prop :=
        let assignment : ℕ → M := fun
          | 0 => x
          | Nat.succ index => params index
        formulaValue zero one add mul le assignment formula
      (holds zero ∧ (∀ x, holds x → holds (add x one))) → ∀ x, holds x
  let powerAxioms {M : Type} (zero one : M) (add mul : M → M → M)
      (le : M → M → Prop) (power : M → M → M) : Prop :=
    (∀ x, power x zero = one) ∧
    (∀ x, power x one = x) ∧
    (∀ x, power one x = one) ∧
    (∀ x y z, power x (add y z) = mul (power x y) (power x z)) ∧
    (∀ x y z, power (mul x y) z = mul (power x z) (power y z)) ∧
    (∀ x y z, power (power x y) z = power x (mul y z)) ∧
    (∀ x y z, strict le one x → (strict le y z ↔ strict le (power x y) (power x z))) ∧
    (∀ x y z, strict le zero x → (strict le y z ↔ strict le (power y x) (power z x))) ∧
    (∀ x, strict le zero x →
      ∃ y, le (power (add one one) y) x ∧ strict le x (power (add one one) (add y one))) ∧
    (∀ x y, strict le zero y →
      ∃ z, le (power z y) x ∧ strict le x (power (add z one) y))
  let bernoulli {M : Type} (zero one : M) (add mul : M → M → M)
      (le : M → M → Prop) (power : M → M → M) (n : ℕ) : Prop :=
    let numeral (k : ℕ) : M := (List.replicate k one).foldr add zero
    -- A pair represents the difference of its two entries.
    let signedAdd (a b : M × M) : M × M := (add a.1 b.1, add a.2 b.2)
    let signedMul (a b : M × M) : M × M :=
      (add (mul a.1 b.1) (mul a.2 b.2), add (mul a.1 b.2) (mul a.2 b.1))
    ∀ x y z, strict le zero y ∧ strict le zero z →
      -- Multiply both sides by the positive numeral n factorial.
      let lhs := mul (numeral (Nat.factorial n)) (mul (power y x) (power z (numeral n)))
      let summand (k : ℕ) : M × M :=
        let falling :=
          (List.range k).foldr (fun j product => signedMul (x, numeral j) product) (one, zero)
        let differencePower := (List.replicate k (y, z)).foldr signedMul (one, zero)
        let weight := mul (numeral (Nat.factorial n / Nat.factorial k))
          (power z (add x (numeral (n - k))))
        signedMul (weight, zero) (signedMul falling differencePower)
      let rhs :=
        (List.range (n + 1)).foldr (fun k sum => signedAdd (summand k) sum) (zero, zero)
      le rhs.1 (add lhs rhs.2)
  -- Countable models suffice for semantic consequence in these languages.
  let conservative (orders : ℕ → Prop) : Prop :=
    ∀ formula : Formula,
      (∀ (M : Type) (zero one : M) (add mul : M → M → M) (le : M → M → Prop)
          (power : M → M → M),
        modelsIOpen zero one add mul le →
        powerAxioms zero one add mul le power →
        (∀ n, orders n → bernoulli zero one add mul le power n) →
        ∀ assignment, formulaValue zero one add mul le assignment formula) →
      ∀ (M : Type) (zero one : M) (add mul : M → M → M) (le : M → M → Prop),
        modelsIOpen zero one add mul le →
        ∀ assignment, formulaValue zero one add mul le assignment formula
  conservative (fun n => n = 1) ∧ conservative (fun n => n = 1 ∨ Odd n)
