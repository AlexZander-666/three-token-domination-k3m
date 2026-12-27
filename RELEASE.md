# Three-token domination on a complete bipartite graph with one shore of size three

[Paper](paper/main.pdf) · [Source](paper/main.tex) · [Reproduction guide](README.md)

For every integer m ≥ 3 the closed domination number of the three-token graph of K₃,ₘ is 2, 5 and 8 for m = 3, 4 and 5 respectively, and ⌊(m+1)²/4⌋ thereafter. A configuration places three indistinguishable tokens on distinct vertices. The case m = 3 was known. The lower bound treats all orders m ≥ 8 in a single calculation.

The following links identify the two Git objects for this edition. In a Git checkout use `git show COMMIT:PATH` to read an object. The online links require publication of the repository. The ZIP includes the source and logs directly.

- [Token47.minimum](https://github.com/AlexZander-666/three-token-domination-k3m/blob/03cdea181f7aa9cbe49e9ec66a1345534c6a2564/formal/Token47/Statement.lean) states the least size over all dominating families of triples.
- [Verification record](https://github.com/AlexZander-666/three-token-domination-k3m/blob/b2020895c9f1a1aead82b1e63f105c2dce0bcbf7/evidence/run.json) binds the source to the [build transcript](evidence/build.log), [kernel log](evidence/kernel.log) and [declaration audit](evidence/audit.log).
