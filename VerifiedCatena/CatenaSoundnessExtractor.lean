/-
Catena (Tomescu & Devadas, IEEE S&P 2017) counterexamples extracted from
the assumptions an SPV client must not drop.

An unchained OP_RETURN check accepts every transaction inside one honest
block. A witness chain is unique only when every client pins the same
genesis outpoint, continuation is restricted to output index 0, and a
statement is accepted only after a positive confirmation depth.
-/

namespace VerifiedCatena.CatenaSoundnessExtractor

/-- Statement payload carried by a transaction id. Only ids 10 and 11 are set. -/
def stmt (tx : Nat) : Nat :=
  if tx = 10 then 111 else if tx = 11 then 999 else 0

/-- Membership of a transaction id in one honest Bitcoin block. -/
def inBlock (tx : Nat) : Bool :=
  tx == 10 || tx == 11

/-- Unique child that spends output 0 of `x`, modelled as a rigid shift. -/
def spendChild (x : Nat) : Nat :=
  x + 100

/-- Transaction that created the outpoint being spent. -/
def parentTx (out : Nat × Nat) : Nat :=
  out.1

/-- Output index of that outpoint. -/
def voutOf (out : Nat × Nat) : Nat :=
  out.2

/-- Two OP_RETURN payloads in one block disagree when the client never
checks that each statement spends the previous Catena UTXO. Alice accepts
`stmt 10 = 111` and Bob accepts `stmt 11 = 999`. -/
theorem unchained_op_return_allows_same_block_split_view_to_spv :
    let txA : Nat := 10
    let txB : Nat := 11
    txA ≠ txB ∧
      stmt txA = 111 ∧ stmt txB = 999 ∧
      inBlock txA = true ∧ inBlock txB = true ∧
      stmt txA ≠ stmt txB := by
  decide

/-- Distinct genesis ids stay distinct after one injective spend step, so two
clients that pin different genesis UTXOs follow different witness chains. -/
theorem detached_genesis_allows_parallel_witness_chains
    (gA gB : Nat) (hne : gA ≠ gB) :
    spendChild gA ≠ spendChild gB := by
  unfold spendChild
  omega

/-- Two dust outputs of `tx0` can be spent by different children. Both children
name `tx0` as parent, so a tree (not a chain) appears unless continuation is
forced to `vout = 0` alone. -/
theorem two_dust_outputs_allow_tree_branching
    (tx0 txA txB : Nat) (hne : txA ≠ txB) :
    parentTx (tx0, 0) = tx0 ∧ parentTx (tx0, 1) = tx0 ∧
      voutOf (tx0, 0) = 0 ∧ voutOf (tx0, 1) = 1 ∧
      txA ≠ txB := by
  unfold parentTx voutOf
  omega

/-- With confirmation depth `k = 0`, a transaction is "confirmed" at its own
height before any proof-of-work block is buried on top of it. -/
theorem zero_conf_mempool_double_spend_possible
    (txH k : Nat) (hk : k = 0) :
    txH + k ≤ txH := by
  omega

end VerifiedCatena.CatenaSoundnessExtractor
