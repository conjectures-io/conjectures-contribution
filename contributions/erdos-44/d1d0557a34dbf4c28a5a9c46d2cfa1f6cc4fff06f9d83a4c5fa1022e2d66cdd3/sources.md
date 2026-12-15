# Sidon extensions for Erdős 44

## Scope and use

This is partial work on the positive direction. It does not settle the conjecture. The declarations are in the namespace Contribution.Erdos44Pruning.

Given the original prefix A inside [1,N] and a Sidon block D inside [2N+1,M], find a set Z hitting the new entries in every equality x+y=a+z with a in A and x,y,z in D. The same point of Z can account for many equalities. Use prune to retain a subset B of D. It loses at most one point per positive gap shared by A and D, plus the size of Z. For a fixed shared gap, the upper endpoint of its occurrence in D is unique. Deleting it deals with all mixed-versus-mixed collisions at that gap. The hit condition deals with the other mixed collisions.

Use extendOfBudget once the block and cover meet its cardinality inequality. The output has the interval, union and real square-root bound needed by the target. The existence of such a block and cover in general remains open here. For example, pruneHigh applies with N=50, L=226 and M=399 to any eligible A and D, without any triple-cover cost. It is a direct use of prune.

For candidates closer to the prefix, sidonOfDecoder can certify the whole union using one decoder equality per ordered pair. The worked example extend50 fixes A = {24,28,38,41,43,49,50}, N=50, and M=399. Its first new entry is 82, below the threshold of prune. For each unordered pair x,y from the explicit twenty marks, including equal pairs, the certificate uses the integer term min(x,y) times 512^(x+y). Sum these terms to reconstruct the constant in decoder50. The pair tests determine whether it works. The example makes no claim about minimality, about all prefixes at N=50, or about all N.

## Provenance

Original AI-assisted draft. OpenAI Codex generated the argument, the Lean text, and a separate exhaustive finite search in C++ and Python that supplied the twenty marks. The formal statements here do not depend on that search or any external certificate file. The finite search itself is outside the claims of this contribution. No prior contribution was imported or modified.

- Target and acceptance context: https://conjectures.io/problems/erdos44-erdos-44
- Mathematical problem: https://www.erdosproblems.com/44
- Target source: https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/44.lean
- The definition of IsSidon: https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjecturesForMathlib/Combinatorics/Basic.lean
- Finset cardinality tools: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Data/Finset/Card.lean
- The prior entry on the textbook upper bound was checked for overlap: https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-44
- Background consulted on structured extensions: https://aixiv.online/abs/2612.01420 and https://mathoverflow.net/questions/501983/
