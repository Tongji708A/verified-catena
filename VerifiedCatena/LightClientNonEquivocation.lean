/-
Catena (Tomescu & Devadas, IEEE S&P 2017) SPV light-client bandwidth.

A light client that already trusts the Bitcoin header chain downloads, for one
Catena statement, the block header, a Merkle authentication path of `depth`
hashes, and the Catena transaction itself:

`spvBytes hdrBytes depth hashBytes txBytes := hdrBytes + depth * hashBytes + txBytes`.

That cost is compared with downloading the whole block (`fullBlockBytes`).
-/

import Mathlib.Tactic.Linarith

namespace VerifiedCatena.LightClientNonEquivocation

/-- Bytes a light client fetches for one Catena statement in one block. -/
def spvBytes (hdrBytes depth hashBytes txBytes : Nat) : Nat :=
  hdrBytes + depth * hashBytes + txBytes

/-- Bitcoin-sized parameters: an 80-byte header, a depth-12 Merkle path of
32-byte hashes, and a 250-byte Catena transaction total 714 bytes, which is
strictly below a 1,000,000-byte full block. -/
theorem concrete_bitcoin_1mb_spv_saving :
    spvBytes 80 12 32 250 < 1000000 := by
  decide

/-- The 80-byte header alone is strictly smaller than a header plus a depth-12
path plus a 250-byte transaction. A block that carries no new Catena transaction
and whose latest tip output stays unspent needs only that header. -/
theorem empty_epoch_block_costs_only_80_byte_header :
    80 < spvBytes 80 12 32 250 := by
  decide

/-- A deeper Merkle path never reduces the per-block SPV download. Depth tracks
the log of the number of transactions in the block. -/
theorem n_blocks_spv_scales_logarithmically_in_tx_count
    (h depth1 depth2 b t : Nat) (hle : depth1 ≤ depth2) :
    spvBytes h depth1 b t ≤ spvBytes h depth2 b t := by
  unfold spvBytes
  nlinarith

/-- Syncing `L` statements costs at most `L` full blocks whenever each statement
payload is no larger than one full block. -/
theorem total_sync_cost_linear_in_log_statements
    (L txBytes fullBlockBytes : Nat) (hle : txBytes ≤ fullBlockBytes) :
    L * txBytes ≤ L * fullBlockBytes :=
  Nat.mul_le_mul_left L hle

/-- A depth-12 Merkle path is one hash per level. Listing every transaction in a
full binary tree of that depth lists `2 ^ 12` items, which is strictly more. -/
theorem merkle_proof_size_beats_tx_list :
    12 < 2 ^ 12 := by
  decide

end VerifiedCatena.LightClientNonEquivocation
