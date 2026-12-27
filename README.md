# Domination in the three-token graph of K₃,ₘ

For closed domination the values are 2, 5 and 8 at m = 3, 4 and 5. For every m ≥ 6 the value is ⌊(m+1)²/4⌋. The case m = 3 already appears in [Remark 3.8 of Benítez-Bobadilla et al.](https://arxiv.org/pdf/2611.15124v1#page=21). See [statement](statement.txt), [full type](formal/Token47/Statement.lean) and [independent target](formal/Token47/Contract.lean).

## Reproduce from a clean checkout

Use Python 3.10 or later, Git, Lean 4.33.1 with leanchecker, and the prebuilt packages pinned in [the manifest](formal/lake-manifest.json). With elan, enter formal first to select the pinned toolchain. The optional dependency preparation step in that directory is `lake exe cache get` in a fresh project with network access. Alternatively set PACKAGES to the absolute path of a matching Lake packages directory. No prebuilt objects for this project are used.

```sh
sha256sum -c SHA256SUMS
cd formal
export PATH="$(lean --print-prefix)/bin:$PATH"
export PACKAGES="${PACKAGES:-$PWD/.lake/packages}"
cd ..
python3 -IB verify.py --packages "$PACKAGES" --out "$PWD/_check"
```

Use a new output directory for each run. Add `--fresh` to also replay the transitive imports of the statement. The checker verifies the Git revisions of the dependency cache, compiles 24 proof modules plus the statement contract one at a time, checks the full type and axiom transcript of 168 named results, tests malformed transcripts and a false cost, and calls leanchecker separately for every module. The only permitted axioms are propext, Classical.choice and Quot.sound. Lean and the pinned libraries constitute the trusted environment. Lean tactics such as omega, grind and nlinarith produce proofs checked by the kernel. The theorem requires neither Python nor an external solver.

## Reading the proof

[Move](formal/Token47/Move.lean), [Cells](formal/Token47/Cells.lean), [Layers](formal/Token47/Layers.lean) and [Packing](formal/Token47/Packing.lean) transport closed domination and size between actual configurations and four families. [PullValid](formal/Token47/PullValid.lean) recovers any family of three-sets with its exact cost, including families that fail to dominate. [PackValid](formal/Token47/PackValid.lean) recovers every legal choice on the relevant coordinates. Values of A outside the two-element sets are immaterial. A left pair is encoded by the left vertex it omits. [Groups](formal/Token47/Groups.lean) and [SmallSets](formal/Token47/SmallSets.lean) construct the upper bounds. For the lower bound, [Exact](formal/Token47/Exact.lean) derives every field of [Ledger](formal/Token47/Ledger.lean) from the same dominating set. [Large](formal/Token47/Large.lean) treats unbounded m. [Statement](formal/Token47/Statement.lean) gives the least size and parity formulas.

The independent paper calculation can be replayed with `python3 -IB arithmetic.py` followed by `python3 -IB independent.py`. The scripts enumerate necessary integer conditions in two orders. The latter compares the complete set with arithmetic.log. The final bin covers every m ≥ 8. The Lean proof uses the actual excess multiplicity at doubly labelled vertices and eliminates inequalities directly. It does not assume the printed table. Use `python3 -IB check.py` for finite tests of the original graph.

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and related work. The code is licensed under Apache-2.0. The manuscript is separate from the software license.
