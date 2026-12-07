# Verified Catena Bitcoin-Anchored Non-Equivocation Logs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-catena/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-catena/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Catena: Efficient Non-equivocation via Bitcoin* by Alin Tomescu and Srinivas Devadas (IEEE Symposium on Security and Privacy 2017, pp. 393–409 / [IACR ePrint 2017/269](https://eprint.iacr.org/2017/269)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Catena** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **UTXO Single-Spend Log Linearity (`SingleSpendWitnessChain.lean`)**: Proves by induction on log index `i` that if Bitcoin enforces at most one confirmed spend per UTXO `(prevTx, outIdx = 0)`, then starting from `genesisTx`, every log height `i` has **at most one** confirmed Catena statement `stmt_i`!
- **SPV Bandwidth Scaling (`LightClientNonEquivocation.lean`)**: Proves `headerBytes + logDepth * hashBytes ≪ fullBlockBytes` (`80 + 12 * 32 = 464 < 1,000,000`, `> 2,100×` smaller per block vs scanning all `OP_RETURN` transactions without UTXO chaining!).
- **`k`-Confirmation Agreement (`ConfirmationDepthSafety.lean`)**: Proves that on any shared finalized chain prefix, two honest auditors reading index `i` obtain `stmt_Alice = stmt_Bob`.
- **Detached-Genesis & `0`-Conf Equivocation Counterexamples (`CatenaSoundnessExtractor.lean`)**: Exhibits (a) silent split-view equivocation if a client verifies `tx_i`'s Bitcoin inclusion without walking UTXO links from `genesisUTXO` (log server funds two parallel chains from `genesis_A ≠ genesis_B`!) and (b) `0`-conf mempool race!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Catena's UTXO-chained `OP_RETURN` log: transaction `tx_{i+1}` spends the unique dust output `utxo_i` of `tx_i`, inheriting Bitcoin's double-spend prohibition | `catena_chain_uniquely_determined_by_genesis`, `no_statement_equivocation_at_any_index`, `strictly_increasing_block_heights`, `at_most_one_spend_blocks_fork_at_step`, `genesis_anchor_pins_step_one`, `genesis_anchor_pins_step_one_ids` | [`SingleSpendWitnessChain.lean`](VerifiedCatena/SingleSpendWitnessChain.lean) |
| Bandwidth savings allowing light clients to download only block headers + `1` Catena tx Merkle path per block instead of full blocks | `concrete_bitcoin_1mb_spv_saving`, `empty_epoch_block_costs_only_80_byte_header`, `n_blocks_spv_scales_logarithmically_in_tx_count`, `total_sync_cost_linear_in_log_statements`, `merkle_proof_size_beats_tx_list` | [`LightClientNonEquivocation.lean`](VerifiedCatena/LightClientNonEquivocation.lean) |
| Fork-resilience invariant: once two clients both wait `k` confirmations on canonical chain `B`, their accepted `i`-th Catena log statements are identical | `confirmed_prefix_monotonic`, `reorg_bounded_below_k_preserves_confirmed_tx`, `unconfirmed_mempool_tx_rejected_when_k_pos`, `earlier_log_entry_more_deeply_confirmed`, `concrete_6_confirmations_check` | [`ConfirmationDepthSafety.lean`](VerifiedCatena/ConfirmationDepthSafety.lean) |
| Zero-confirmation mempool equivocation (`k = 0`) and detached new-genesis UTXO attack when clients skip chain-walk back to `genesisUTXO` | `unchained_op_return_allows_same_block_split_view_to_spv`, `detached_genesis_allows_parallel_witness_chains`, `two_dust_outputs_allow_tree_branching`, `zero_conf_mempool_double_spend_possible` | [`CatenaSoundnessExtractor.lean`](VerifiedCatena/CatenaSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Plain `OP_RETURN` Timestamps Allow Silent Equivocation to Light Clients Without UTXO Spending Links ([`CatenaSoundnessExtractor.lean`](VerifiedCatena/CatenaSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If a log server merely posts `OP_RETURN(stmt)` in arbitrary Bitcoin transactions without chaining each tx to spend the previous tx's unique UTXO `0`, the server can include **two** conflicting statements `stmt_A ≠ stmt_B` in the **same** Bitcoin block and show Merkle path `A` to Alice and Merkle path `B` to Bob—light clients who don't download full blocks cannot tell `stmt_B` also existed!
   - **Our Solution**: We formalize this exact same-block dual-`OP_RETURN` split-view witness and prove why Catena's single-UTXO spend chain forces `tx_A = tx_B` (`stmt_A = stmt_B`) via Bitcoin's UTXO uniqueness.
2. **Multi-Output Equivocation If Log Transaction Creates Two Spendable Dust Outputs ([`SingleSpendWitnessChain.lean`](VerifiedCatena/SingleSpendWitnessChain.lean))**:
   - **Open Problem During Verification**: If `tx_i` creates two outputs `out_0, out_1` and light clients accept spending **either** output, the log server branches into two valid trees!
   - **Our Solution**: We pin the canonical continuation rule strictly to output index `vout = 0`!

## Scope

This repository mechanizes single-UTXO witness-chain uniqueness, SPV light-client bandwidth savings, `k`-confirmation agreement, and same-block dual-`OP_RETURN` / multi-output equivocation defenses of Catena.

## Axiom Audit

[`VerifiedCatena/Audit/Axioms.lean`](VerifiedCatena/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCatena/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_catena,
  author       = {Xu, Hao},
  title        = {{Verified Catena}: A {Lean~4} Formalization of Single-Spend Witness Transaction Chains, Light-Client SPV Non-Equivocation, Fork-Depth Confirmation Finality, and Unspent-Tip Double-Spend Defenses},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-catena}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Catena: Efficient Non-equivocation via Bitcoin* by Alin Tomescu and Srinivas Devadas (IEEE Symposium on Security and Privacy 2017, pp. 393–409 / [IACR ePrint 2017/269](https://eprint.iacr.org/2017/269)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
