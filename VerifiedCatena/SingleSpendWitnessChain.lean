/-
Catena (Tomescu & Devadas, IEEE S&P 2017) single-spend UTXO witness chain.

`spendChild` maps each confirmed Catena transaction id `tx_i` (output index 0)
to the unique confirmed Bitcoin transaction that spends `(tx_i, 0)`.
A valid chain `c` from `genesis` satisfies
`c 0 = genesis ∧ ∀ i, c (i + 1) = spendChild (c i)`.
-/

namespace VerifiedCatena.SingleSpendWitnessChain

/-- A chain is anchored at `genesis` and each next id is the unique spend of output 0. -/
def IsWitnessChain (spendChild : Nat → Nat) (genesis : Nat) (c : Nat → Nat) : Prop :=
  c 0 = genesis ∧ ∀ i, c (i + 1) = spendChild (c i)

/-- Two witness chains that share a genesis id are equal at every index. -/
theorem catena_chain_uniquely_determined_by_genesis
    (spendChild : Nat → Nat) (genesis : Nat) (c1 c2 : Nat → Nat)
    (h1 : c1 0 = genesis ∧ ∀ i, c1 (i + 1) = spendChild (c1 i))
    (h2 : c2 0 = genesis ∧ ∀ i, c2 (i + 1) = spendChild (c2 i)) :
    ∀ n, c1 n = c2 n := by
  intro n
  induction n with
  | zero =>
    rw [h1.1, h2.1]
  | succ n ih =>
    rw [h1.2 n, h2.2 n, ih]

/-- The same index of two genesis-anchored chains carries the same statement. -/
theorem no_statement_equivocation_at_any_index
    (spendChild : Nat → Nat) (genesis : Nat) (c1 c2 : Nat → Nat)
    (h1 : c1 0 = genesis ∧ ∀ i, c1 (i + 1) = spendChild (c1 i))
    (h2 : c2 0 = genesis ∧ ∀ i, c2 (i + 1) = spendChild (c2 i))
    (stmt : Nat → Nat) (n : Nat) :
    stmt (c1 n) = stmt (c2 n) := by
  rw [catena_chain_uniquely_determined_by_genesis spendChild genesis c1 c2 h1 h2 n]

/-- Strictly increasing block heights grow at least linearly along the chain. -/
theorem strictly_increasing_block_heights
    (height : Nat → Nat) (c : Nat → Nat)
    (hinc : ∀ i, height (c i) < height (c (i + 1))) :
    ∀ n, height (c 0) + n ≤ height (c n) := by
  intro n
  induction n with
  | zero =>
    omega
  | succ n ih =>
    have hstep : height (c n) < height (c (n + 1)) := hinc n
    omega

/-- At most one confirmed transaction can spend a given output. -/
theorem at_most_one_spend_blocks_fork_at_step
    {U Tx : Type} (spends : U → Tx → Prop) (u : U) (txA txB : Tx)
    (hA : spends u txA) (hB : spends u txB)
    (huniq : ∀ tx1 tx2, spends u tx1 → spends u tx2 → tx1 = tx2) :
    txA = txB :=
  huniq txA txB hA hB

/-- Index 0 is the genesis id `g` and index 1 is `spendChild` of that id, so the first step is `spendChild g`. -/
theorem genesis_anchor_pins_step_one
    (spendChild : Nat → Nat) (c : Nat → Nat) (g : Nat)
    (h0 : c 0 = g) (h1 : c 1 = spendChild (c 0)) :
    c 1 = spendChild g := by
  rw [h1, h0]

/-- Same one-step pin, phrased on the two ids so substitution closes the goal. -/
theorem genesis_anchor_pins_step_one_ids
    (spendChild : Nat → Nat) (c0 c1 g : Nat)
    (h0 : c0 = g) (h1 : c1 = spendChild c0) :
    c1 = spendChild g := by
  subst_vars
  rfl

end VerifiedCatena.SingleSpendWitnessChain
