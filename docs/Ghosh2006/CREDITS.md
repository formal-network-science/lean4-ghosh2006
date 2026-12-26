# Credits

How this formalization was made.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.358, in the VS Code extension, in one session. The model of the main session
  and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3,
  with the conventions of the collection. The choices that they leave open were made without questions to the
  maintainer: every cited result is proved, and each claim that fails as printed is stated in the closest correct
  form.
- Review: no person has reviewed the proofs. Sub-agents other than the writer, all Claude Opus 5.6, checked the
  statements against the paper, compared the proofs with the paper's arguments and with the cited sources, searched
  the literature, and checked the report and the README.

## First formalization (2026-12-26)

How it was made:

- The main session read the paper, which has no TeX source, and wrote the inventory of the claims, the
  definitions and the statements, with the Challenge.
- A sub-agent read the cited sources, looked for errata and earlier formalizations, and reported the exact
  statements of the cited results.
- A second sub-agent compared the statements with the paper. On its advice a counterexample to the claim on the
  roots of (11), the analyticity in the matrix and the spectrum of `L` were added, and hypotheses that no proof
  needs were removed.
- The main session wrote the proofs, those of the cited results included, the audit, the routes and the Solution.
- A third sub-agent compared the proofs with the paper and the cited sources. Its corrections concerned
  docstrings, attributions and the use of cited results in the proofs, and one claim that was missing: the
  edge that the heuristic chooses maximizes both bounds.
- A fourth sub-agent searched the literature for the account in Section 10 of the report.
- The main session wrote the report, the README and the metadata of the submission, and ran the audit of the
  axioms, the route check and Comparator.
- A fifth sub-agent checked the report and the README against the paper, the Lean code and the literature. It confirmed
  the findings. Its corrections concerned the credit to Maas (1987), the general form of the secular equation, and the
  account of later work.

Figures, from the start (2026-12-26 08:24 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-26
09:29 PST):

- Elapsed time: 1.08 h.
- Sub-agents: 4, at most two at a time, with 0.5 h of work in all.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 207 | 0.43 M | 1.34 M | 29 M |
| Sub-agents | 194 | 0.16 M | 0.86 M | 11 M |

- Model calls: Claude Opus 5.6, 131 by the main session and 79 by sub-agents.

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came
after that commit: the check of the report by the fifth sub-agent and its corrections, these credits, the metadata
of the submission, and the last checks.
