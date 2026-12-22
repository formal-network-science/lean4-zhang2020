# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper, decided that
  the shared multigraph core of the collection is built in its root library, and that each paper of
  the collection has a repository of its own.
- Formalization: Claude Code 2.1.353, in the VS Code extension, with the model Claude Opus 5.5
  (`claude-opus-5-5`) for the main session and for every sub-agent, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus
  5.5) checked the statements against the TeX source, compared the proofs with the paper's
  derivations, and checked the report's findings and its account of the literature against the TeX
  source and the sources.
- From the collection's root library, NetworkScience: the Dirichlet integral, from the
  formalization of Peixoto (2014), and the counts of pairings of half-edges of King (2004) and
  Peixoto (2012), from the formalization of Peixoto (2012). From the library of the family of the
  stochastic block model, NetSciSbm: the factorization of the likelihood of Eq. (1), the prior on
  `θ`, the count of the partition prior and the microcanonical likelihood with its normalization.

## First formalization (2026-12-19)

How it was made:

- The main session read the paper's TeX source (arXiv 2006.14493v3) and compared it with the
  published version, wrote the inventory of its claims, and checked numerically the claims it found
  suspect (the counterexample of E5, the formulas of E6 to E15, the witnesses of Section II A).
- It wrote the definitions, the statements of every section, the Challenge and the Solution. An
  independent sub-agent checked every statement against the TeX source and recomputed every claimed
  error; its findings (two statements false in degenerate cases, a claimed error that is not one,
  claims without a statement) were applied before the baseline commit of the statements.
- Six sub-agents proved the library in parallel, one per part: Section II with the artificial
  networks, Section II A with the appendices and Section V, the priors and integrals, the
  microcanonical formulation and the local move, the Markov chains with Hastings (1970) and the
  inference algorithm, and the resolution limit. The last found that a statement of the exact
  maximizer, written by the main session, was false for large windows; it was restated and the same
  sub-agent proved it.
- The main session ran the audit of the axioms and the route check, removed the unused hypotheses,
  and wrote the bridges to the collection's root library; a sub-agent renamed and placed the helper
  code, merged duplicates, moved general mathematics to [`Zhang2020/Basic/`](../../Zhang2020/Basic) and merged the
  repository's main branch twice; another proved the normalizations of Peixoto (2017) from the counts
  of Peixoto (2012). The main session made the Challenge pass Comparator.
- Independent sub-agents compared the proofs with the paper's derivations, drafted the account of
  the literature, and checked the report's findings and the literature against the TeX source and
  the sources; the main session wrote the documents and applied the corrections.
- The work was done in lean4-sbm, the repository that the collection first gave to its papers on the
  stochastic block model. When the maintainer gave each paper a repository of its own, the main
  session moved the formalization to NetworkScience 0.3.0, whose root library took the general
  modules and the counts of pairings that the papers share, and then to this repository.
- Further sub-agents studied the claims of Sections III and IV A beyond the formalization, and
  independent sub-agents checked their work. Their checks corrected the report's account of the
  resolution limit of Papamichalis and Ruane and the reason given for the departure of [`merge_iff`](../../Zhang2020/Resolution/Modularity.lean#L351),
  and gave the module [`Zhang2020/Resolution/Merge.lean`](../../Zhang2020/Resolution/Merge.lean), adapted from a scratch file of theirs.

Figures, from the session transcripts:

| | to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-19, 16:18 to 20:00 PST, UTC-8) | the whole session, the move and the further checks included (16:18 to 22:48 PST) |
| --- | --- | --- |
| elapsed time | 3.7 h | 6.5 h |
| sub-agents | 12 launched, at most 6 at once, one resumed | 18 launched, at most 6 at once, one resumed |
| sub-agent work | 5.5 h; 1,150 tool calls | 10.1 h; 1,808 tool calls |
| sub-agent tokens | 2.09M output, 4.68M input, 275M cache reads | 3.50M output, 8.11M input, 436M cache reads |
| main session | 264 tool calls; 0.56M output, 0.93M input, 152M cache reads | 456 tool calls; 0.72M output, 1.35M input, 203M cache reads |
| model calls, all to `claude-opus-5-5` | 263 main, 1,091 sub-agents | 457 main, 1,680 sub-agents |

The figures leave out the work of the other sessions on lean4-sbm (the layout of several
papers, the formalizations of Peixoto (2012) and Peixoto (2014), the collection's root library), and
the pauses between the maintainer's messages.

## Streamlining (2026-12-21)

At the maintainer's request, relayed by the session that plans the papers on the stochastic block
model, the main session removed the lemmas that no result, Solution theorem or document used, merged
a count of tuples that [`Zhang2020/Basic/`](../../Zhang2020/Basic) had twice, and named in the audit the declarations that the
documents cite besides the paper's results. It then searched Mathlib and NetworkScience for each
general lemma of [`Zhang2020/Basic/`](../../Zhang2020/Basic), with `exact?` on each statement and by name, and found none of them
there. Last, it required NetSciSbm, the library of the family of the stochastic block model, and
proved from it the factorization of the likelihood of Eq. (1), the moments of the prior on `θ`, the
count of the partition prior and the normalization of the microcanonical likelihood, through one
bridge each; no statement of the paper's
results, of the definitions or of the Challenge changed.

Figures, from the session transcript, from 14:18 PST, when the work's first branch was made, to
14:51 PST: 0.5 h elapsed; no sub-agents; 94 tool calls; tokens 0.09M output, 0.21M input, 58M cache
reads; 97 model calls, to `claude-opus-5-5`.

At the request of the same session, the main session then required the package MarkovChains
([lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains)) and proved from it the
convergence theorem for finite irreducible aperiodic Markov chains, which [`Zhang2020/Basic/`](../../Zhang2020/Basic) had
proved by Doeblin's argument. The theorem, with its statement, went to
[`Zhang2020/External/Feller1968/`](../../Zhang2020/External/Feller1968) as [`External.Feller1968.tendsto_pow_apply`](../../Zhang2020/External/Feller1968/Convergence.lean#L50), and the definition of
aperiodicity stayed in [`Zhang2020/Basic/`](../../Zhang2020/Basic); no statement of the paper's results, of the definitions or
of the Challenge changed. Figures, from the session transcript, from 17:41 to 17:48 PST: 0.1 h
elapsed; no sub-agents; 53 tool calls; tokens 0.05M output, 0.17M input, 7M cache reads; 50 model
calls, to `claude-opus-5-5`.

When the collection moved to NetworkScience 0.4.0 and NetSciSbm 0.3.0, the same session asked the
main session to move the formalization to the new pins and to use the general lemmas that NetSciSbm
gained. It removed from [`Zhang2020/Basic/`](../../Zhang2020/Basic) the integrals against the exponential density, the sum of
a product of summable families over the functions to `ℕ`, the bounds on `log n!` from Stirling's
formula and the splitting of a product over the pairs `i < j`, which the library states in the same
or a more general form, and proved the count of the tuples with a given sum from the library's
count by multiset coefficients. It also removed a lemma on factorials that nothing used; no
statement of the paper's results, of the definitions or of the Challenge changed. Figures, from the
session transcript, from 18:09 to 18:18 PST: 0.2 h elapsed; no sub-agents; 50 tool calls; tokens
0.04M output, 0.07M input, 12M cache reads; 50 model calls, to `claude-opus-5-5`.
