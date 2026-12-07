/-
Catena (Tomescu & Devadas, IEEE S&P 2017) k-confirmation finality.

A log entry included at height `txH` is confirmed once the chain tip satisfies
`txH + k ≤ tipHeight`. A reorganization shorter than `k` cannot pull a
confirmed entry back out of the stable prefix.
-/

namespace VerifiedCatena.ConfirmationDepthSafety

/-- Catena finality: the entry at `txH` has at least `k` blocks of confirmation under `tip`. -/
def IsKConfirmed (txH k tip : Nat) : Prop :=
  txH + k ≤ tip

/-- Growing the honest tip never drops an already confirmed entry. -/
theorem confirmed_prefix_monotonic
    (txH k tip1 tip2 : Nat)
    (hconf : txH + k ≤ tip1) (htips : tip1 ≤ tip2) :
    txH + k ≤ tip2 := by
  omega

/-- A fork of depth strictly below `k` still leaves the confirmed entry on the surviving prefix. -/
theorem reorg_bounded_below_k_preserves_confirmed_tx
    (txH k tip reorgDepth : Nat)
    (hconf : txH + k ≤ tip) (hreorg : reorgDepth < k) :
    txH < tip - reorgDepth + 1 := by
  omega

/-- A transaction still only in the mempool (one block above the tip) is not k-confirmed when `k ≥ 1`. -/
theorem unconfirmed_mempool_tx_rejected_when_k_pos
    (txH k tip : Nat)
    (hmem : txH = tip + 1) (hk : 1 ≤ k) :
    ¬ (txH + k ≤ tip) := by
  omega

/-- An earlier log height is confirmed at least one block more deeply than a later confirmed height. -/
theorem earlier_log_entry_more_deeply_confirmed
    (h1 h2 k tip : Nat)
    (hearlier : h1 < h2) (hconf : h2 + k ≤ tip) :
    h1 + (k + 1) ≤ tip := by
  omega

/-- Bitcoin-scale check: height 800000 with k = 6 is confirmed at tip 800006. -/
theorem concrete_6_confirmations_check :
    let txH : Nat := 800000
    let k : Nat := 6
    let tip : Nat := 800006
    txH + k ≤ tip := by
  decide

end VerifiedCatena.ConfirmationDepthSafety
